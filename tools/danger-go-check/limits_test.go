package main

import (
	"encoding/json"
	"os"
	"path/filepath"
	"strconv"
	"testing"
)

// Exercise the checker's own flag parser, JSON encoding and exit status.
func checkJSON(t *testing.T, src string, flags ...string) CheckReport {
	t.Helper()
	dir := t.TempDir()
	path := filepath.Join(dir, "main.go")
	if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	out, err := os.CreateTemp(dir, "report")
	if err != nil {
		t.Fatal(err)
	}
	defer out.Close()
	stdout := os.Stdout
	os.Stdout = out
	defer func() { os.Stdout = stdout }()
	code := run(append(append([]string{"--json"}, flags...), path))
	if _, err := out.Seek(0, 0); err != nil {
		t.Fatal(err)
	}
	var report CheckReport
	if err := json.NewDecoder(out).Decode(&report); err != nil {
		t.Fatal(err)
	}
	if report.ExitCode != code {
		t.Fatalf("JSON exit code %d, actual exit code %d", report.ExitCode, code)
	}
	return report
}

func TestCLIStateLimit(t *testing.T) {
	const src = "package main\nfunc main() { go func() {}() }"
	// After spawn either goroutine may return first. Both paths end at
	// the same state, so a limit of five can finish on a revisit.
	for _, n := range []string{"0", "-1", "invalid", "18446744073709551616"} {
		r := checkJSON(t, src, "--max-states", n)
		if r.ExitCode != 2 || r.Outcome != "error" || r.Error == nil || r.Verdict != nil {
			t.Fatalf("invalid limit %s: %+v", n, r)
		}
	}
	for _, n := range []int{1, 3, 4} {
		r := checkJSON(t, src, "--max-states", strconv.Itoa(n))
		if r.ExitCode != 2 || r.Outcome != "incomplete" || r.States != n || r.Verdict != nil ||
			len(r.Entries) != 1 || r.Entries[0].Outcome != "incomplete" || r.Entries[0].States != n {
			t.Fatalf("limit %d: %+v", n, r)
		}
	}
	r := checkJSON(t, src, "--max-states=5")
	if r.ExitCode != 0 || r.Outcome != "pass" || r.States != 5 {
		t.Fatalf("exact limit: %+v", r)
	}
}

func TestLargeFiniteEntryHasNoDefaultLimit(t *testing.T) {
	const src = `package main
import "sync"
func main() {
	var mu sync.Mutex
	for i := 0; i < 41000; i++ {
		mu.Lock()
		mu.Unlock()
	}
}
`
	r := checkJSON(t, src)
	if r.ExitCode != 0 || r.Outcome != "pass" || r.States != 205_004 {
		t.Fatalf("unlimited exploration: %+v", r)
	}
	t.Logf("%d distinct states", r.States)
}

func TestTraceAfterReleasingExpandedStates(t *testing.T) {
	f := &FuncModel{Name: "main"}
	for i := 1; i <= 32; i++ {
		f.Insts = append(f.Insts, Inst{Kind: OpNop, Loc: Loc{File: "main.go", Line: i}})
	}
	f.Insts = append(f.Insts, Inst{Kind: OpPanic, Loc: Loc{File: "main.go", Line: 33}})
	prog := &ProgramModel{Funcs: map[string]*FuncModel{"main": f}}
	if r := exploreEntry(prog, "main", 0); r.Outcome != "incomplete" || r.States != 0 {
		t.Fatalf("zero slots: %+v", r)
	}
	if r := exploreEntry(prog, "main", 32); r.Outcome != "incomplete" || r.States != 32 {
		t.Fatalf("cutoff before failure: %+v", r)
	}
	r := exploreEntry(prog, "main", 33)
	if r.Outcome != "fail" || r.Finding == nil || r.Finding.Kind != ViolationPanic || len(r.Finding.Trace) != 33 {
		t.Fatalf("failure at exact limit: %+v", r)
	}
	for i, step := range r.Finding.Trace {
		if step.Step != i+1 || step.Line != i+1 || step.File != "main.go" {
			t.Fatalf("trace step %d: %+v", i+1, step)
		}
	}
}

func TestLocalCycleCannotHideOtherGoroutines(t *testing.T) {
	for _, worker := range []string{`panic("visible")`, `x := 1; _ = x; panic("after locals")`} {
		src := "package main\nfunc main() {\n go func() { " + worker + " }()\n for {}\n}"
		r := checkJSON(t, src, "--max-states=10")
		if r.Outcome != "fail" || r.Verdict == nil || *r.Verdict != "panic" {
			t.Fatalf("worker %s hidden by local loop: %+v", worker, r)
		}
	}
}

func TestLocalCycleStillCountsOnlyNewStates(t *testing.T) {
	const src = "package main\nfunc main() { go func() {}(); for {} }"
	// The initial state, then the looping parent with the worker runnable
	// and with the worker done. Neither loop back consumes a slot.
	r := checkJSON(t, src, "--max-states=2")
	if r.Outcome != "incomplete" || r.States != 2 {
		t.Fatalf("a runnable worker needs a third state: %+v", r)
	}
	r = checkJSON(t, src, "--max-states=3")
	if r.Outcome != "pass" || r.States != 3 {
		t.Fatalf("cycle should close at capacity: %+v", r)
	}
}
