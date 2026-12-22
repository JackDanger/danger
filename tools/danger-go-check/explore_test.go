package main

import (
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func checkGoSource(t *testing.T, src string) EntryReport {
	t.Helper()
	dir := t.TempDir()
	path := filepath.Join(dir, "main.go")
	if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	models, err := extractTarget(path)
	if err != nil {
		t.Fatalf("extractTarget failed: %v", err)
	}
	if len(models) == 0 || len(models[0].Entries) == 0 {
		t.Fatalf("expected at least one entry point")
	}
	return exploreEntry(models[0], models[0].Entries[0], 50000)
}

func TestDataRaceLostUpdate(t *testing.T) {
	src := `package main

import "sync"

func main() {
	count := 0
	var wg sync.WaitGroup
	wg.Add(2)
	go func() {
		defer wg.Done()
		count++
	}()
	go func() {
		defer wg.Done()
		count++
	}()
	wg.Wait()
	//danger:invariant count == 2
}
`
	res := checkGoSource(t, src)
	if res.Outcome != "fail" || res.Finding == nil {
		t.Fatalf("expected failure, got %+v", res)
	}
	if res.Finding.Kind != ViolationDataRace {
		t.Fatalf("expected data_race, got %s (%s)", res.Finding.Kind, res.Finding.Message)
	}
	if res.Finding.File != "main.go" || res.Finding.Line == 0 {
		t.Fatalf("expected file:line location, got %s:%d", res.Finding.File, res.Finding.Line)
	}
	if len(res.Finding.Trace) == 0 {
		t.Fatalf("expected non-empty counterexample trace")
	}
}

func TestGoroutineLeakBlockedSend(t *testing.T) {
	src := `package main

func main() {
	ch := make(chan int)
	go func() {
		ch <- 1
		ch <- 2
	}()
	_ = <-ch
}
`
	res := checkGoSource(t, src)
	if res.Outcome != "fail" || res.Finding == nil {
		t.Fatalf("expected failure, got %+v", res)
	}
	if res.Finding.Kind != ViolationGoroutineLeak {
		t.Fatalf("expected goroutine_leak, got %s (%s)", res.Finding.Kind, res.Finding.Message)
	}
	if res.Finding.Line != 7 {
		t.Fatalf("expected leak at line 7, got line %d (%s)", res.Finding.Line, res.Finding.Message)
	}
}

func TestDeadlockChannelCycle(t *testing.T) {
	src := `package main

func main() {
	a := make(chan int)
	b := make(chan int)
	go func() {
		<-a
		b <- 1
	}()
	<-b
	a <- 1
}
`
	res := checkGoSource(t, src)
	if res.Outcome != "fail" || res.Finding == nil {
		t.Fatalf("expected deadlock, got %+v", res)
	}
	if res.Finding.Kind != ViolationDeadlock {
		t.Fatalf("expected deadlock, got %s (%s)", res.Finding.Kind, res.Finding.Message)
	}
}

func TestLockOrderInversionDeadlock(t *testing.T) {
	src := `package main

import "sync"

func main() {
	var muA, muB sync.Mutex
	var wg sync.WaitGroup
	wg.Add(2)
	go func() {
		defer wg.Done()
		muA.Lock()
		muB.Lock()
		muB.Unlock()
		muA.Unlock()
	}()
	go func() {
		defer wg.Done()
		muB.Lock()
		muA.Lock()
		muA.Unlock()
		muB.Unlock()
	}()
	wg.Wait()
}
`
	res := checkGoSource(t, src)
	if res.Outcome != "fail" || res.Finding == nil {
		t.Fatalf("expected failure, got %+v", res)
	}
	if res.Finding.Kind != ViolationDeadlock && res.Finding.Kind != ViolationLockOrderInversion {
		t.Fatalf("expected deadlock or lock_order_inversion, got %s (%s)", res.Finding.Kind, res.Finding.Message)
	}
}

func TestPotentialLockOrderInversionNonDeadlocking(t *testing.T) {
	// Sequential lock acquisitions in opposite order (no runtime deadlock because of wg.Wait between them),
	// yet AB/BA lock order inversion is still detected!
	src := `package main

import "sync"

func main() {
	var muA, muB sync.Mutex
	var wg sync.WaitGroup
	wg.Add(1)
	go func() {
		defer wg.Done()
		muA.Lock()
		muB.Lock()
		muB.Unlock()
		muA.Unlock()
	}()
	wg.Wait()
	wg.Add(1)
	go func() {
		defer wg.Done()
		muB.Lock()
		muA.Lock()
		muA.Unlock()
		muB.Unlock()
	}()
	wg.Wait()
}
`
	res := checkGoSource(t, src)
	if res.Outcome != "fail" || res.Finding == nil {
		t.Fatalf("expected lock-order inversion warning, got %+v", res)
	}
	if res.Finding.Kind != ViolationLockOrderInversion {
		t.Fatalf("expected lock_order_inversion, got %s (%s)", res.Finding.Kind, res.Finding.Message)
	}
}

func TestSendOnClosedChannel(t *testing.T) {
	src := `package main

import "sync"

func main() {
	ch := make(chan int, 2)
	var wg sync.WaitGroup
	wg.Add(2)
	go func() {
		defer wg.Done()
		ch <- 42
	}()
	go func() {
		defer wg.Done()
		close(ch)
	}()
	wg.Wait()
}
`
	res := checkGoSource(t, src)
	if res.Outcome != "fail" || res.Finding == nil {
		t.Fatalf("expected closed_channel failure, got %+v", res)
	}
	if res.Finding.Kind != ViolationClosedChannel {
		t.Fatalf("expected closed_channel, got %s (%s)", res.Finding.Kind, res.Finding.Message)
	}
	if !strings.Contains(res.Finding.Message, "send on closed channel") {
		t.Fatalf("unexpected message: %s", res.Finding.Message)
	}
}

func TestDoubleCloseChannel(t *testing.T) {
	src := `package main

import "sync"

func main() {
	ch := make(chan int, 1)
	var wg sync.WaitGroup
	wg.Add(2)
	go func() {
		defer wg.Done()
		close(ch)
	}()
	go func() {
		defer wg.Done()
		close(ch)
	}()
	wg.Wait()
}
`
	res := checkGoSource(t, src)
	if res.Outcome != "fail" || res.Finding == nil {
		t.Fatalf("expected double close failure, got %+v", res)
	}
	if res.Finding.Kind != ViolationClosedChannel {
		t.Fatalf("expected closed_channel, got %s", res.Finding.Kind)
	}
}

func TestUserInvariantViolation(t *testing.T) {
	src := `package main

import "sync"

func main() {
	var mu sync.Mutex
	var wg sync.WaitGroup
	count := 0
	wg.Add(2)
	go func() {
		defer wg.Done()
		mu.Lock()
		v := count
		mu.Unlock()
		mu.Lock()
		count = v + 1
		mu.Unlock()
	}()
	go func() {
		defer wg.Done()
		mu.Lock()
		v := count
		mu.Unlock()
		mu.Lock()
		count = v + 1
		mu.Unlock()
	}()
	wg.Wait()
	//danger:invariant count == 2
}
`
	res := checkGoSource(t, src)
	if res.Outcome != "fail" || res.Finding == nil {
		t.Fatalf("expected invariant failure, got %+v", res)
	}
	if res.Finding.Kind != ViolationInvariant {
		t.Fatalf("expected invariant, got %s (%s)", res.Finding.Kind, res.Finding.Message)
	}
}

func TestCleanMutexCounterPasses(t *testing.T) {
	src := `package main

import "sync"

func main() {
	var mu sync.Mutex
	var wg sync.WaitGroup
	count := 0
	wg.Add(2)
	go func() {
		defer wg.Done()
		mu.Lock()
		defer mu.Unlock()
		count++
	}()
	go func() {
		defer wg.Done()
		mu.Lock()
		defer mu.Unlock()
		count++
	}()
	wg.Wait()
	//danger:invariant count == 2
}
`
	res := checkGoSource(t, src)
	if res.Outcome != "pass" {
		t.Fatalf("expected pass, got %s (finding=%+v)", res.Outcome, res.Finding)
	}
}

func TestCleanAtomicCounterPasses(t *testing.T) {
	src := `package main

import (
	"sync"
	"sync/atomic"
)

func main() {
	var count atomic.Int64
	var wg sync.WaitGroup
	wg.Add(2)
	go func() {
		defer wg.Done()
		count.Add(1)
	}()
	go func() {
		defer wg.Done()
		count.Add(1)
	}()
	wg.Wait()
	got := count.Load()
	//danger:invariant got == 2
}
`
	res := checkGoSource(t, src)
	if res.Outcome != "pass" {
		t.Fatalf("expected pass, got %s (finding=%+v)", res.Outcome, res.Finding)
	}
}

func TestCleanWorkerPoolPasses(t *testing.T) {
	src := `package main

import "sync"

func main() {
	jobs := make(chan int, 3)
	results := make(chan int, 3)
	var wg sync.WaitGroup

	for w := 0; w < 2; w++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for j := range jobs {
				results <- j * 2
			}
		}()
	}

	jobs <- 1
	jobs <- 2
	close(jobs)
	wg.Wait()
	close(results)

	total := 0
	for r := range results {
		total += r
	}
	//danger:invariant total == 6
}
`
	res := checkGoSource(t, src)
	if res.Outcome != "pass" {
		t.Fatalf("expected pass, got %s (finding=%+v)", res.Outcome, res.Finding)
	}
}

func TestCleanStructMethodAndSelectPasses(t *testing.T) {
	src := `package main

import "sync"

type SafeCounter struct {
	mu    sync.Mutex
	value int
}

func (c *SafeCounter) Inc() {
	c.mu.Lock()
	defer c.mu.Unlock()
	c.value++
}

func main() {
	c := &SafeCounter{}
	done := make(chan int, 1)
	var wg sync.WaitGroup
	wg.Add(2)
	go func() {
		defer wg.Done()
		c.Inc()
		select {
		case done <- 1:
		default:
		}
	}()
	go func() {
		defer wg.Done()
		c.Inc()
	}()
	wg.Wait()
	select {
	case <-done:
	default:
	}
}
`
	res := checkGoSource(t, src)
	if res.Outcome != "pass" {
		t.Fatalf("expected pass, got %s (finding=%+v)", res.Outcome, res.Finding)
	}
}

func TestJSONOutputFormat(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "ok.go")
	err := os.WriteFile(path, []byte(`package main
import "sync"
func main() {
	var mu sync.Mutex
	var wg sync.WaitGroup
	x := 0
	wg.Add(1)
	go func() {
		defer wg.Done()
		mu.Lock()
		x++
		mu.Unlock()
	}()
	wg.Wait()
	_ = x
}
`), 0o644)
	if err != nil {
		t.Fatal(err)
	}
	// Verify JSON serialization works cleanly.
	models, err := extractTarget(path)
	if err != nil {
		t.Fatal(err)
	}
	er := exploreEntry(models[0], "main", 10000)
	v := "pass"
	rep := CheckReport{
		Version:  1,
		Command:  "check",
		Kind:     "go_check",
		Input:    path,
		Explorer: "go-local",
		Outcome:  er.Outcome,
		Verdict:  &v,
		States:   er.States,
		ExitCode: 0,
		Entries:  []EntryReport{er},
	}
	b, err := json.Marshal(rep)
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(string(b), `"outcome":"pass"`) {
		t.Fatalf("unexpected json: %s", string(b))
	}
}

func TestRWMutexCleanReaders(t *testing.T) {
	src := `package main

import "sync"

func main() {
	var rw sync.RWMutex
	var wg sync.WaitGroup
	val := 0
	rw.Lock()
	val = 10
	rw.Unlock()

	wg.Add(2)
	go func() {
		defer wg.Done()
		rw.RLock()
		_ = val
		rw.RUnlock()
	}()
	go func() {
		defer wg.Done()
		rw.RLock()
		_ = val
		rw.RUnlock()
	}()
	wg.Wait()
}
`
	res := checkGoSource(t, src)
	if res.Outcome != "pass" {
		t.Fatalf("expected pass for concurrent RLock readers, got %s (%+v)", res.Outcome, res.Finding)
	}
}

func TestTopLevelGlobalInvariant(t *testing.T) {
	src := `package main

import "sync"

//danger:invariant balanceA + balanceB == 100

var (
	mu       sync.Mutex
	balanceA = 50
	balanceB = 50
)

func main() {
	var wg sync.WaitGroup
	wg.Add(1)
	go func() {
		defer wg.Done()
		mu.Lock()
		balanceA -= 10
		balanceB += 10
		mu.Unlock()
	}()
	wg.Wait()
}
`
	res := checkGoSource(t, src)
	if res.Outcome != "fail" || res.Finding == nil || res.Finding.Kind != ViolationInvariant {
		t.Fatalf("expected global invariant violation during transfer, got %+v", res)
	}
}

func TestMultiFileGoPackage(t *testing.T) {
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte("module example.com/multi\n\ngo 1.21\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	poolSrc := `package main

import "sync"

func RunBatch(n int) int {
	jobs := make(chan int, 4)
	results := make(chan int, 4)
	var wg sync.WaitGroup
	for w := 0; w < 2; w++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for v := range jobs {
				results <- v + 1
			}
		}()
	}
	for i := 0; i < n; i++ {
		jobs <- i
	}
	close(jobs)
	wg.Wait()
	close(results)
	sum := 0
	for r := range results {
		sum += r
	}
	return sum
}
`
	mainSrc := `package main

func main() {
	total := RunBatch(2)
	//danger:invariant total == 3
}
`
	if err := os.WriteFile(filepath.Join(dir, "pool.go"), []byte(poolSrc), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "main.go"), []byte(mainSrc), 0o644); err != nil {
		t.Fatal(err)
	}
	models, err := extractTarget(dir)
	if err != nil {
		t.Fatal(err)
	}
	if len(models) != 1 {
		t.Fatalf("expected 1 package model, got %d", len(models))
	}
	res := exploreEntry(models[0], "main", 50000)
	if res.Outcome != "pass" {
		t.Fatalf("expected multi-file package to pass, got %s (%+v)", res.Outcome, res.Finding)
	}
}

func TestDeferFuncWithReturnDoesNotStackOverflow(t *testing.T) {
	src := `package main

import "sync"

func main() {
	var wg sync.WaitGroup
	wg.Add(1)
	go func() {
		defer wg.Done()
		defer func() {
			if true {
				return
			}
		}()
	}()
	wg.Wait()
}
`
	res := checkGoSource(t, src)
	if res.Outcome != "pass" {
		t.Fatalf("expected defer func with early return to run remaining defers and pass, got %s (%+v)", res.Outcome, res.Finding)
	}
}

func TestUnnamedReceiverMethodInlineDoesNotPanic(t *testing.T) {
	src := `package main

import "sync"

type Tag struct{}

func (Tag) Kind() int { return 1 }

func main() {
	var wg sync.WaitGroup
	t := Tag{}
	wg.Add(1)
	go func() {
		defer wg.Done()
		_ = t.Kind()
	}()
	wg.Wait()
}
`
	res := checkGoSource(t, src)
	if res.Outcome != "pass" {
		t.Fatalf("expected unnamed receiver method call to pass without panicking, got %s (%+v)", res.Outcome, res.Finding)
	}
}

func TestGenericReceiverMethodAndExplicitEntry(t *testing.T) {
	dir := t.TempDir()
	src := `package work

import "sync"

type Box[T any] struct {
	mu sync.Mutex
	ch chan int
}

func (b *Box[T]) worker(wg *sync.WaitGroup) {
	defer wg.Done()
	for range b.ch {
		b.mu.Lock()
		b.mu.Unlock()
	}
}

func (b *Box[T]) Run() {
	b.ch = make(chan int, 2)
	var wg sync.WaitGroup
	wg.Add(1)
	go b.worker(&wg)
	b.ch <- 1
	close(b.ch)
	wg.Wait()
}
`
	file := filepath.Join(dir, "box.go")
	if err := os.WriteFile(file, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	models, err := extractTarget(file)
	if err != nil {
		t.Fatal(err)
	}
	if len(models) != 1 {
		t.Fatalf("expected 1 model, got %d", len(models))
	}
	if _, ok := models[0].Funcs["Box.Run"]; !ok {
		t.Fatalf("expected generic method Box.Run in Funcs, got keys %v", models[0].Funcs)
	}
	res := exploreEntry(models[0], "Box.Run", 20000)
	if res.Outcome != "pass" {
		t.Fatalf("expected Box.Run to pass, got %s (%+v)", res.Outcome, res.Finding)
	}
}

func TestRangeLoopClosureCapture(t *testing.T) {
	src := `package main

import "sync"

func main() {
	var wg sync.WaitGroup
	items := []int{1, 2}
	ch := make(chan int, 2)
	for i := range items {
		wg.Add(1)
		go func(v int) {
			defer wg.Done()
			ch <- v
		}(i)
	}
	wg.Wait()
	close(ch)
	for range ch {
	}
}
`
	res := checkGoSource(t, src)
	if res.Outcome != "pass" {
		t.Fatalf("expected range loop goroutine pool to pass, got %s (%+v)", res.Outcome, res.Finding)
	}
}

func TestNormalizeGoTargetWildcard(t *testing.T) {
	cases := map[string]string{
		"":            ".",
		"...":         ".",
		"./...":       ".",
		"./pkg/...":   "./pkg",
		"/tmp/a/...":  "/tmp/a",
		"/tmp/a/b.go": "/tmp/a/b.go",
	}
	for in, want := range cases {
		if got := normalizeGoTarget(in); got != want {
			t.Errorf("normalizeGoTarget(%q) = %q, want %q", in, got, want)
		}
	}
}


