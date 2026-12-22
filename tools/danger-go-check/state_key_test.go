package main

import "testing"

func TestStateKeySeparatesFields(t *testing.T) {
	a := &execState{Goroutines: []goroutineState{{Func: "main", Locals: map[string]int64{"x": 7}}}}
	b := a.clone()
	delete(b.Goroutines[0].Locals, "x")
	b.Shared["x"] = 7
	// A flat sequence of names and numbers placed x=7 in the same
	// position in both encodings, despite the different scope.
	if a.canonicalKey() == b.canonicalKey() {
		t.Fatal("a local must not alias a shared variable")
	}
	a.Goroutines[0].HeldLocks = []string{"a", "b"}
	b = a.clone()
	b.Goroutines[0].HeldLocks = []string{"a\x00b"}
	if a.canonicalKey() == b.canonicalKey() {
		t.Fatal("string boundaries lost")
	}
}

// Goroutine 0 wrote x, then sent the buffered message. Goroutine 1
// knows only the earlier epoch until it receives the message.
func withClockHistory(before, write, latest int) *execState {
	return &execState{
		NextGID: 2,
		Goroutines: []goroutineState{
			{ID: 0, Func: "writer", Done: true, VC: map[int]int{0: latest}},
			{ID: 1, Func: "reader", VC: map[int]int{0: before, 1: 3}},
		},
		Shared: map[string]int64{"x": 1},
		Chans: map[string]*chanState{
			"c": {
				Cap: 1, Closed: true,
				Buf:     []chanItem{{Val: 1, SendVC: map[int]int{0: write}}},
				CloseVC: map[int]int{0: latest},
			},
		},
		Mutexes:     map[string]*mutexState{"mu": {Owner: -1, ReleaseVC: map[int]int{0: write}}},
		WGs:         map[string]*wgState{"wg": {DoneVC: map[int]int{0: write}}},
		AtomicRelVC: map[string]map[int]int{"flag": {0: write}},
		LastWrite:   map[string]*accessInfo{"x": {GID: 0, Clock: write, Loc: Loc{File: "w.go", Line: 3}}},
		LastReads:   map[string]map[int]accessInfo{"y": {0: {GID: 0, Clock: write}}},
	}
}

func TestClockRanksPreserveEveryLiveSource(t *testing.T) {
	base := withClockHistory(1, 2, 3)
	key := base.canonicalKey()
	if key != withClockHistory(10, 500, 10000).canonicalKey() {
		t.Fatal("gaps between epochs or comparisons across components changed the key")
	}
	for name, change := range map[string]func(*execState){
		"goroutine": func(s *execState) { s.Goroutines[1].VC[0] = 2 },
		"message":   func(s *execState) { s.Chans["c"].Buf[0].SendVC[0] = 1 },
		"close":     func(s *execState) { s.Chans["c"].CloseVC[0] = 1 },
		"unlock":    func(s *execState) { s.Mutexes["mu"].ReleaseVC[0] = 1 },
		"done":      func(s *execState) { s.WGs["wg"].DoneVC[0] = 1 },
		"atomic":    func(s *execState) { s.AtomicRelVC["flag"][0] = 1 },
		"write":     func(s *execState) { s.LastWrite["x"].Clock = 1 },
		"read":      func(s *execState) { s.LastReads["y"][0] = accessInfo{GID: 0, Clock: 1} },
	} {
		t.Run(name, func(t *testing.T) {
			other := base.clone()
			change(other)
			if other.canonicalKey() == key {
				t.Fatal("different synchronization histories collapsed")
			}
		})
	}
}

func TestEqualBufferedValuesCanLeadToDifferentRaceVerdicts(t *testing.T) {
	ex := explorer{prog: &ProgramModel{Funcs: map[string]*FuncModel{
		"reader": {Insts: []Inst{
			{Kind: OpChanRecv, Var: "c"},
			{Kind: OpLoadShared, Var: "x", Dst: "v"},
		}},
	}}}
	for _, send := range []int{1, 2} {
		state := withClockHistory(1, 2, 3)
		state.Chans["c"].Buf[0].SendVC[0] = send
		nodes := []bfsNode{{}}
		next, violation, _ := ex.stepAll(state, "reader", nodes, 0)
		if violation != nil || len(next) != 1 {
			t.Fatalf("expected one successful receive, got %v, %v", next, violation)
		}
		_, violation, _ = ex.stepAll(next[0].next, "reader", nodes, 0)
		if send == 1 && (violation == nil || violation.Kind != ViolationDataRace) {
			t.Fatalf("message sent before write should expose a race, got %+v", violation)
		}
		if send == 2 && violation != nil {
			t.Fatalf("message carrying the write should order the read, got %+v", violation)
		}
	}
}

func TestClockOnlyLoopClosesAtCapacity(t *testing.T) {
	const src = `package main
import "sync"
func main() {
	var mu sync.Mutex
	for { mu.Lock(); mu.Unlock() }
}
`
	r := checkJSON(t, src, "--max-states=5")
	if r.Outcome != "pass" || r.States != 5 {
		t.Fatalf("loop did not close when only absolute epochs changed: %+v", r)
	}
}
