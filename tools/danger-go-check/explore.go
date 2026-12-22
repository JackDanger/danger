package main

import (
	"fmt"
	"hash/fnv"
	"sort"
	"strings"
)

type accessInfo struct {
	GID   int
	Clock int
	Loc   Loc
}

type chanItem struct {
	Val    int64
	SendVC map[int]int
}

type chanState struct {
	Cap     int
	Closed  bool
	Buf     []chanItem
	CloseVC map[int]int
}

type mutexState struct {
	Owner     int // -1 if unlocked
	Readers   map[int]int
	ReleaseVC map[int]int
}

type wgState struct {
	Count  int
	DoneVC map[int]int
}

type goroutineState struct {
	ID        int
	Func      string
	PC        int
	Locals    map[string]int64
	Done      bool
	HeldLocks []string
	VC        map[int]int
}

type execState struct {
	Goroutines   []goroutineState
	Shared       map[string]int64
	Chans        map[string]*chanState
	Mutexes      map[string]*mutexState
	WGs          map[string]*wgState
	LastWrite    map[string]*accessInfo
	LastReads    map[string]map[int]accessInfo
	AtomicRelVC  map[string]map[int]int
	NextGID      int
}

type lockEdge struct {
	From string
	To   string
	Loc  Loc
}

func cloneVC(vc map[int]int) map[int]int {
	out := make(map[int]int, len(vc))
	for k, v := range vc {
		out[k] = v
	}
	return out
}

func joinVC(dst, src map[int]int) map[int]int {
	if dst == nil {
		dst = make(map[int]int)
	}
	for k, v := range src {
		if v > dst[k] {
			dst[k] = v
		}
	}
	return dst
}

func (s *execState) clone() *execState {
	ns := &execState{
		Goroutines:  make([]goroutineState, len(s.Goroutines)),
		Shared:      make(map[string]int64, len(s.Shared)),
		Chans:       make(map[string]*chanState, len(s.Chans)),
		Mutexes:     make(map[string]*mutexState, len(s.Mutexes)),
		WGs:         make(map[string]*wgState, len(s.WGs)),
		LastWrite:   make(map[string]*accessInfo, len(s.LastWrite)),
		LastReads:   make(map[string]map[int]accessInfo, len(s.LastReads)),
		AtomicRelVC: make(map[string]map[int]int, len(s.AtomicRelVC)),
		NextGID:     s.NextGID,
	}
	for i, g := range s.Goroutines {
		ng := goroutineState{
			ID:        g.ID,
			Func:      g.Func,
			PC:        g.PC,
			Locals:    make(map[string]int64, len(g.Locals)),
			Done:      g.Done,
			HeldLocks: append([]string(nil), g.HeldLocks...),
			VC:        cloneVC(g.VC),
		}
		for k, v := range g.Locals {
			ng.Locals[k] = v
		}
		ns.Goroutines[i] = ng
	}
	for k, v := range s.Shared {
		ns.Shared[k] = v
	}
	for k, ch := range s.Chans {
		nch := &chanState{
			Cap:     ch.Cap,
			Closed:  ch.Closed,
			Buf:     make([]chanItem, len(ch.Buf)),
			CloseVC: cloneVC(ch.CloseVC),
		}
		for i, item := range ch.Buf {
			nch.Buf[i] = chanItem{Val: item.Val, SendVC: cloneVC(item.SendVC)}
		}
		ns.Chans[k] = nch
	}
	for k, mu := range s.Mutexes {
		nmu := &mutexState{
			Owner:     mu.Owner,
			Readers:   make(map[int]int, len(mu.Readers)),
			ReleaseVC: cloneVC(mu.ReleaseVC),
		}
		for rk, rv := range mu.Readers {
			nmu.Readers[rk] = rv
		}
		ns.Mutexes[k] = nmu
	}
	for k, wg := range s.WGs {
		ns.WGs[k] = &wgState{
			Count:  wg.Count,
			DoneVC: cloneVC(wg.DoneVC),
		}
	}
	for k, lw := range s.LastWrite {
		cp := *lw
		ns.LastWrite[k] = &cp
	}
	for k, lr := range s.LastReads {
		nlr := make(map[int]accessInfo, len(lr))
		for rk, rv := range lr {
			nlr[rk] = rv
		}
		ns.LastReads[k] = nlr
	}
	for k, avc := range s.AtomicRelVC {
		ns.AtomicRelVC[k] = cloneVC(avc)
	}
	return ns
}

// canonicalHash computes a deterministic fingerprint of program control + memory + sync state
// (excluding vector clock history so equivalent states deduplicate cleanly).
func (s *execState) canonicalHash() uint64 {
	h := fnv.New64a()
	writeStr := func(str string) {
		_, _ = h.Write([]byte(str))
		_, _ = h.Write([]byte{0})
	}
	writeInt := func(v int64) {
		var b [8]byte
		for i := 0; i < 8; i++ {
			b[i] = byte(v >> (8 * i))
		}
		_, _ = h.Write(b[:])
	}

	writeInt(int64(len(s.Goroutines)))
	for _, g := range s.Goroutines {
		writeStr(g.Func)
		writeInt(int64(g.PC))
		if g.Done {
			writeInt(1)
		} else {
			writeInt(0)
		}
		var lkeys []string
		for k := range g.Locals {
			lkeys = append(lkeys, k)
		}
		sort.Strings(lkeys)
		for _, k := range lkeys {
			writeStr(k)
			writeInt(g.Locals[k])
		}
		for _, lk := range g.HeldLocks {
			writeStr(lk)
		}
	}

	var skeys []string
	for k := range s.Shared {
		skeys = append(skeys, k)
	}
	sort.Strings(skeys)
	for _, k := range skeys {
		writeStr(k)
		writeInt(s.Shared[k])
	}

	var ckeys []string
	for k := range s.Chans {
		ckeys = append(ckeys, k)
	}
	sort.Strings(ckeys)
	for _, k := range ckeys {
		ch := s.Chans[k]
		writeStr(k)
		writeInt(int64(ch.Cap))
		if ch.Closed {
			writeInt(1)
		} else {
			writeInt(0)
		}
		writeInt(int64(len(ch.Buf)))
		for _, item := range ch.Buf {
			writeInt(item.Val)
		}
	}

	var mkeys []string
	for k := range s.Mutexes {
		mkeys = append(mkeys, k)
	}
	sort.Strings(mkeys)
	for _, k := range mkeys {
		mu := s.Mutexes[k]
		writeStr(k)
		writeInt(int64(mu.Owner))
		var rids []int
		for rid := range mu.Readers {
			rids = append(rids, rid)
		}
		sort.Ints(rids)
		for _, rid := range rids {
			writeInt(int64(rid))
			writeInt(int64(mu.Readers[rid]))
		}
	}

	var wkeys []string
	for k := range s.WGs {
		wkeys = append(wkeys, k)
	}
	sort.Strings(wkeys)
	for _, k := range wkeys {
		writeStr(k)
		writeInt(int64(s.WGs[k].Count))
	}

	return h.Sum64()
}

func evalExpr(e Expr, locals map[string]int64, shared map[string]int64) int64 {
	switch e.Kind {
	case ExprConst:
		if e.IsBool {
			if e.Bool {
				return 1
			}
			return 0
		}
		return e.Int
	case ExprVar:
		if locals != nil {
			if v, ok := locals[e.Name]; ok {
				return v
			}
		}
		if shared != nil {
			if v, ok := shared[e.Name]; ok {
				return v
			}
		}
		return 0
	case ExprUnary:
		v := evalExpr(*e.Left, locals, shared)
		switch e.Op {
		case "!":
			if v == 0 {
				return 1
			}
			return 0
		case "-":
			return -v
		case "+":
			return v
		}
		return v
	case ExprBinary:
		l := evalExpr(*e.Left, locals, shared)
		r := evalExpr(*e.Right, locals, shared)
		switch e.Op {
		case "+":
			return l + r
		case "-":
			return l - r
		case "*":
			return l * r
		case "/":
			if r != 0 {
				return l / r
			}
			return 0
		case "%":
			if r != 0 {
				return l % r
			}
			return 0
		case "==":
			return boolToInt(l == r)
		case "!=":
			return boolToInt(l != r)
		case "<":
			return boolToInt(l < r)
		case "<=":
			return boolToInt(l <= r)
		case ">":
			return boolToInt(l > r)
		case ">=":
			return boolToInt(l >= r)
		case "&&":
			return boolToInt(l != 0 && r != 0)
		case "||":
			return boolToInt(l != 0 || r != 0)
		case "&":
			return l & r
		case "|":
			return l | r
		case "^":
			return l ^ r
		}
	}
	return 0
}

func boolToInt(b bool) int64 {
	if b {
		return 1
	}
	return 0
}

type bfsNode struct {
	state     *execState
	parentIdx int
	step      TraceStep
}

func reconstructTrace(nodes []bfsNode, idx int, extra *TraceStep) []TraceStep {
	var rev []TraceStep
	if extra != nil {
		rev = append(rev, *extra)
	}
	cur := idx
	for cur > 0 {
		rev = append(rev, nodes[cur].step)
		cur = nodes[cur].parentIdx
	}
	out := make([]TraceStep, len(rev))
	for i := range rev {
		step := rev[len(rev)-1-i]
		step.Step = i + 1
		out[i] = step
	}
	return out
}

func ensureMutex(s *execState, name string) *mutexState {
	if mu, ok := s.Mutexes[name]; ok {
		return mu
	}
	mu := &mutexState{
		Owner:     -1,
		Readers:   make(map[int]int),
		ReleaseVC: make(map[int]int),
	}
	s.Mutexes[name] = mu
	return mu
}

func ensureWG(s *execState, name string) *wgState {
	if wg, ok := s.WGs[name]; ok {
		return wg
	}
	wg := &wgState{
		DoneVC: make(map[int]int),
	}
	s.WGs[name] = wg
	return wg
}

func ensureChan(s *execState, name string) *chanState {
	if ch, ok := s.Chans[name]; ok {
		return ch
	}
	// Default unbuffered nil/uninitialized chan fallback.
	ch := &chanState{
		Cap:     0,
		CloseVC: make(map[int]int),
	}
	s.Chans[name] = ch
	return ch
}

type explorer struct {
	prog      *ProgramModel
	lockGraph map[string]map[string]Loc // lockA -> lockB -> acquisition Loc
}

func exploreEntry(prog *ProgramModel, entry string, maxStates int) EntryReport {
	fm, ok := prog.Funcs[entry]
	if !ok {
		return EntryReport{
			Entry:   entry,
			Outcome: "error",
		}
	}
	incomplete := func(states int) EntryReport {
		return EntryReport{
			Entry: entry, File: fm.Loc.File, Line: fm.Loc.Line,
			Outcome: "incomplete", States: states,
		}
	}
	if maxStates <= 0 {
		return incomplete(0)
	}
	ex := &explorer{
		prog:      prog,
		lockGraph: make(map[string]map[string]Loc),
	}

	initState := &execState{
		Goroutines: []goroutineState{
			{
				ID:     0,
				Func:   entry,
				PC:     0,
				Locals: make(map[string]int64),
				VC:     map[int]int{0: 1},
			},
		},
		Shared:      make(map[string]int64),
		Chans:       make(map[string]*chanState),
		Mutexes:     make(map[string]*mutexState),
		WGs:         make(map[string]*wgState),
		LastWrite:   make(map[string]*accessInfo),
		LastReads:   make(map[string]map[int]accessInfo),
		AtomicRelVC: make(map[string]map[int]int),
		NextGID:     1,
	}
	for name, decl := range prog.Shared {
		if decl.IsChan {
			initState.Chans[name] = &chanState{
				Cap:     decl.ChanCap,
				CloseVC: make(map[int]int),
			}
		} else if decl.IsMutex || decl.IsRWMutex {
			initState.Mutexes[name] = &mutexState{
				Owner:     -1,
				Readers:   make(map[int]int),
				ReleaseVC: make(map[int]int),
			}
		} else if decl.IsWG {
			initState.WGs[name] = &wgState{
				DoneVC: make(map[int]int),
			}
		} else if decl.IsBool {
			initState.Shared[name] = boolToInt(decl.InitBool)
		} else {
			initState.Shared[name] = decl.InitInt
		}
	}

	nodes := []bfsNode{{state: initState, parentIdx: -1}}
	visited := map[uint64]bool{initState.canonicalHash(): true}
	var lockInvFinding *Finding

	for curIdx := 0; curIdx < len(nodes); curIdx++ {
		cur := nodes[curIdx].state
		// Only queued states need execution snapshots. Counterexamples
		// follow parent indices and recorded steps, even after expansion.
		nodes[curIdx].state = nil

		// 1. Check global //danger:invariant predicates.
		for _, inv := range prog.Invariants {
			if evalExpr(inv.Expr, nil, cur.Shared) == 0 {
				return EntryReport{
					Entry:   entry,
					File:    fm.Loc.File,
					Line:    fm.Loc.Line,
					Outcome: "fail",
					States:  len(nodes),
					Finding: &Finding{
						Kind:    ViolationInvariant,
						Entry:   entry,
						Message: fmt.Sprintf("invariant violated: %s", inv.Raw),
						File:    inv.Loc.File,
						Line:    inv.Loc.Line,
						States:  len(nodes),
						Trace:   reconstructTrace(nodes, curIdx, nil),
					},
				}
			}
		}

		// 2. Check enabled-transition concurrent data races (two runnable goroutines
		// simultaneously about to access the same non-atomic shared variable with at least one write).
		if race := ex.checkConcurrentRace(cur, entry, nodes, curIdx); race != nil {
			return EntryReport{
				Entry:   entry,
				File:    fm.Loc.File,
				Line:    fm.Loc.Line,
				Outcome: "fail",
				States:  len(nodes),
				Finding: race,
			}
		}

		// 3. Generate all enabled transitions from cur.
		transitions, violation, invWarn := ex.stepAll(cur, entry, nodes, curIdx)
		if violation != nil {
			return EntryReport{
				Entry:   entry,
				File:    fm.Loc.File,
				Line:    fm.Loc.Line,
				Outcome: "fail",
				States:  len(nodes),
				Finding: violation,
			}
		}
		if invWarn != nil && lockInvFinding == nil {
			lockInvFinding = invWarn
		}

		// 4. If no transitions are enabled, check for clean exit, goroutine leak, or deadlock!
		if len(transitions) == 0 {
			mainDone := cur.Goroutines[0].Done
			var stuck []goroutineState
			for _, g := range cur.Goroutines {
				if !g.Done {
					stuck = append(stuck, g)
				}
			}
			if len(stuck) > 0 {
				first := stuck[0]
				stuckInst := ex.instOf(first)
				if mainDone {
					return EntryReport{
						Entry:   entry,
						File:    fm.Loc.File,
						Line:    fm.Loc.Line,
						Outcome: "fail",
						States:  len(nodes),
						Finding: &Finding{
							Kind:    ViolationGoroutineLeak,
							Entry:   entry,
							Message: fmt.Sprintf("goroutine leak: %d goroutine(s) still blocked after %s returned (goroutine %d blocked at %s)", len(stuck), entry, first.ID, stuckInst.Source),
							File:    stuckInst.Loc.File,
							Line:    stuckInst.Loc.Line,
							States:  len(nodes),
							Trace:   reconstructTrace(nodes, curIdx, &TraceStep{
								Goroutine: first.ID,
								Func:      first.Func,
								File:      stuckInst.Loc.File,
								Line:      stuckInst.Loc.Line,
								Action:    fmt.Sprintf("leaked (blocked on %s)", stuckInst.Source),
							}),
						},
					}
				}
				var blockedDesc []string
				for _, sg := range stuck {
					si := ex.instOf(sg)
					blockedDesc = append(blockedDesc, fmt.Sprintf("g%d (%s) at %s:%d [%s]", sg.ID, sg.Func, si.Loc.File, si.Loc.Line, si.Source))
				}
				kind := ViolationDeadlock
				msg := fmt.Sprintf("deadlock: all %d active goroutine(s) are blocked: %s", len(stuck), strings.Join(blockedDesc, "; "))
				// If blocked on mutexes with a lock-order cycle, note it clearly!
				otherFile, otherLine := "", 0
				if len(stuck) >= 2 {
					si2 := ex.instOf(stuck[1])
					otherFile, otherLine = si2.Loc.File, si2.Loc.Line
				}
				return EntryReport{
					Entry:   entry,
					File:    fm.Loc.File,
					Line:    fm.Loc.Line,
					Outcome: "fail",
					States:  len(nodes),
					Finding: &Finding{
						Kind:      kind,
						Entry:     entry,
						Message:   msg,
						File:      stuckInst.Loc.File,
						Line:      stuckInst.Loc.Line,
						OtherFile: otherFile,
						OtherLine: otherLine,
						States:    len(nodes),
						Trace:     reconstructTrace(nodes, curIdx, &TraceStep{
							Goroutine: first.ID,
							Func:      first.Func,
							File:      stuckInst.Loc.File,
							Line:      stuckInst.Loc.Line,
							Action:    fmt.Sprintf("deadlocked waiting on %s", stuckInst.Source),
						}),
					},
				}
			}
			continue
		}

		for _, tr := range transitions {
			h := tr.next.canonicalHash()
			if !visited[h] {
				if len(nodes) >= maxStates {
					return incomplete(len(nodes))
				}
				visited[h] = true
				nodes = append(nodes, bfsNode{
					state:     tr.next,
					parentIdx: curIdx,
					step:      tr.step,
				})
			}
		}
	}

	// If no immediate deadlock/race/leak occurred, report any detected potential lock-order inversion!
	if lockInvFinding != nil {
		lockInvFinding.States = len(nodes)
		return EntryReport{
			Entry:   entry,
			File:    fm.Loc.File,
			Line:    fm.Loc.Line,
			Outcome: "fail",
			States:  len(nodes),
			Finding: lockInvFinding,
		}
	}

	return EntryReport{
		Entry:   entry,
		File:    fm.Loc.File,
		Line:    fm.Loc.Line,
		Outcome: "pass",
		States:  len(nodes),
	}
}

func (ex *explorer) instOf(g goroutineState) Inst {
	fm, ok := ex.prog.Funcs[g.Func]
	if !ok || g.PC < 0 || g.PC >= len(fm.Insts) {
		return Inst{Kind: OpReturn, Source: "return"}
	}
	return fm.Insts[g.PC]
}

func (ex *explorer) checkConcurrentRace(s *execState, entry string, nodes []bfsNode, curIdx int) *Finding {
	type pendingAccess struct {
		g     goroutineState
		inst  Inst
		write bool
	}
	var accesses []pendingAccess
	for _, g := range s.Goroutines {
		if g.Done {
			continue
		}
		inst := ex.instOf(g)
		if inst.IsAtomic {
			continue
		}
		if inst.Kind == OpLoadShared {
			accesses = append(accesses, pendingAccess{g: g, inst: inst, write: false})
		} else if inst.Kind == OpStoreShared {
			accesses = append(accesses, pendingAccess{g: g, inst: inst, write: true})
		}
	}
	for i := 0; i < len(accesses); i++ {
		for j := i + 1; j < len(accesses); j++ {
			a, b := accesses[i], accesses[j]
			if a.g.ID == b.g.ID || a.inst.Var != b.inst.Var {
				continue
			}
			if !a.write && !b.write {
				continue
			}
			// Two distinct goroutines are simultaneously ready to access the same
			// non-atomic shared variable, with at least one write!
			kindStr := "write/write"
			if !a.write || !b.write {
				kindStr = "read/write"
			}
			return &Finding{
				Kind:      ViolationDataRace,
				Entry:     entry,
				Message:   fmt.Sprintf("data race (%s) on `%s` between goroutine %d (%s:%d) and goroutine %d (%s:%d)", kindStr, shortVarName(a.inst.Var), a.g.ID, a.inst.Loc.File, a.inst.Loc.Line, b.g.ID, b.inst.Loc.File, b.inst.Loc.Line),
				File:      a.inst.Loc.File,
				Line:      a.inst.Loc.Line,
				OtherFile: b.inst.Loc.File,
				OtherLine: b.inst.Loc.Line,
				States:    len(nodes),
				Trace: reconstructTrace(nodes, curIdx, &TraceStep{
					Goroutine: a.g.ID,
					Func:      a.g.Func,
					File:      a.inst.Loc.File,
					Line:      a.inst.Loc.Line,
					Action:    fmt.Sprintf("concurrent %s with g%d at %s:%d (%s)", a.inst.Source, b.g.ID, b.inst.Loc.File, b.inst.Loc.Line, b.inst.Source),
				}),
			}
		}
	}
	return nil
}

type transition struct {
	next *execState
	step TraceStep
}

func (ex *explorer) recordLockOrder(held []string, acquired string, loc Loc) (Loc, bool) {
	for _, h := range held {
		if h == acquired {
			continue
		}
		if ex.lockGraph[h] == nil {
			ex.lockGraph[h] = make(map[string]Loc)
		}
		if _, exists := ex.lockGraph[h][acquired]; !exists {
			ex.lockGraph[h][acquired] = loc
		}
		// Check if acquired -> ... -> h already exists (cycle!)
		if reverseLoc, cyclic := ex.hasPath(acquired, h); cyclic {
			return reverseLoc, true
		}
	}
	return Loc{}, false
}

func (ex *explorer) hasPath(from, to string) (Loc, bool) {
	visited := map[string]bool{from: true}
	queue := []string{from}
	for len(queue) > 0 {
		cur := queue[0]
		queue = queue[1:]
		for nxt, loc := range ex.lockGraph[cur] {
			if nxt == to {
				return loc, true
			}
			if !visited[nxt] {
				visited[nxt] = true
				queue = append(queue, nxt)
			}
		}
	}
	return Loc{}, false
}

func (ex *explorer) stepAll(cur *execState, entry string, nodes []bfsNode, curIdx int) ([]transition, *Finding, *Finding) {
	var out []transition
	var lockWarn *Finding

	// Optimization: if a goroutine is executing a purely thread-local step
	// (OpEvalAssign, OpBranch, OpJump, OpNop, OpMakeChan), we can run a single
	// deterministic goroutine's local step first (partial-order reduction!) without
	// missing ANY interleavings of shared state, channels, mutexes, or atomics!
	for gi, g := range cur.Goroutines {
		if g.Done {
			continue
		}
		inst := ex.instOf(g)
		if isPureLocal(inst.Kind) {
			ns, step, finding := ex.execLocal(cur, gi, inst, entry, nodes, curIdx)
			if finding != nil {
				return nil, finding, lockWarn
			}
			return []transition{{next: ns, step: step}}, nil, lockWarn
		}
	}

	// Otherwise every active goroutine is at a visible concurrency operation (or Return/Assert/Panic).
	for gi, g := range cur.Goroutines {
		if g.Done {
			continue
		}
		inst := ex.instOf(g)
		switch inst.Kind {
		case OpReturn:
			ns := cur.clone()
			ns.Goroutines[gi].Done = true
			out = append(out, transition{
				next: ns,
				step: TraceStep{Goroutine: g.ID, Func: g.Func, File: inst.Loc.File, Line: inst.Loc.Line, Action: "return"},
			})

		case OpPanic:
			return nil, &Finding{
				Kind:    ViolationPanic,
				Entry:   entry,
				Message: fmt.Sprintf("panic: %s", inst.Message),
				File:    inst.Loc.File,
				Line:    inst.Loc.Line,
				States:  len(nodes),
				Trace: reconstructTrace(nodes, curIdx, &TraceStep{
					Goroutine: g.ID, Func: g.Func, File: inst.Loc.File, Line: inst.Loc.Line, Action: inst.Source,
				}),
			}, lockWarn

		case OpAssert:
			if evalExpr(inst.Expr, g.Locals, cur.Shared) == 0 {
				return nil, &Finding{
					Kind:    ViolationInvariant,
					Entry:   entry,
					Message: fmt.Sprintf("invariant violated: %s", inst.Message),
					File:    inst.Loc.File,
					Line:    inst.Loc.Line,
					States:  len(nodes),
					Trace: reconstructTrace(nodes, curIdx, &TraceStep{
						Goroutine: g.ID, Func: g.Func, File: inst.Loc.File, Line: inst.Loc.Line, Action: inst.Source,
					}),
				}, lockWarn
			}
			ns := cur.clone()
			ns.Goroutines[gi].PC++
			out = append(out, transition{
				next: ns,
				step: TraceStep{Goroutine: g.ID, Func: g.Func, File: inst.Loc.File, Line: inst.Loc.Line, Action: inst.Source},
			})

		case OpSpawn:
			ns := cur.clone()
			parent := &ns.Goroutines[gi]
			childID := ns.NextGID
			ns.NextGID++
			childVC := cloneVC(parent.VC)
			childVC[childID] = 1
			parent.VC[parent.ID]++
			parent.PC++

			childLocals := make(map[string]int64)
			if childFn, ok := ex.prog.Funcs[inst.FuncName]; ok {
				for idx, pname := range childFn.Params {
					if idx < len(inst.Args) {
						childLocals[pname] = evalExpr(inst.Args[idx], g.Locals, cur.Shared)
					}
				}
			}
			ns.Goroutines = append(ns.Goroutines, goroutineState{
				ID:     childID,
				Func:   inst.FuncName,
				PC:     0,
				Locals: childLocals,
				VC:     childVC,
			})
			out = append(out, transition{
				next: ns,
				step: TraceStep{Goroutine: g.ID, Func: g.Func, File: inst.Loc.File, Line: inst.Loc.Line, Action: fmt.Sprintf("spawn g%d (%s)", childID, inst.Source)},
			})

		case OpLoadShared:
			if !inst.IsAtomic {
				if lw := cur.LastWrite[inst.Var]; lw != nil && lw.GID != g.ID && lw.Clock > g.VC[lw.GID] {
					return nil, &Finding{
						Kind:      ViolationDataRace,
						Entry:     entry,
						Message:   fmt.Sprintf("data race (read/write) on `%s` between goroutine %d (%s:%d) and goroutine %d (%s:%d)", shortVarName(inst.Var), g.ID, inst.Loc.File, inst.Loc.Line, lw.GID, lw.Loc.File, lw.Loc.Line),
						File:      inst.Loc.File,
						Line:      inst.Loc.Line,
						OtherFile: lw.Loc.File,
						OtherLine: lw.Loc.Line,
						States:    len(nodes),
						Trace: reconstructTrace(nodes, curIdx, &TraceStep{
							Goroutine: g.ID, Func: g.Func, File: inst.Loc.File, Line: inst.Loc.Line, Action: inst.Source,
						}),
					}, lockWarn
				}
			}
			ns := cur.clone()
			ng := &ns.Goroutines[gi]
			val := ns.Shared[inst.Var]
			ng.Locals[inst.Dst] = val
			ng.PC++
			ng.VC[ng.ID]++
			if !inst.IsAtomic {
				if ns.LastReads[inst.Var] == nil {
					ns.LastReads[inst.Var] = make(map[int]accessInfo)
				}
				ns.LastReads[inst.Var][ng.ID] = accessInfo{GID: ng.ID, Clock: ng.VC[ng.ID], Loc: inst.Loc}
			}
			out = append(out, transition{
				next: ns,
				step: TraceStep{Goroutine: g.ID, Func: g.Func, File: inst.Loc.File, Line: inst.Loc.Line, Action: fmt.Sprintf("%s (= %d)", inst.Source, val)},
			})

		case OpStoreShared:
			if !inst.IsAtomic {
				if lw := cur.LastWrite[inst.Var]; lw != nil && lw.GID != g.ID && lw.Clock > g.VC[lw.GID] {
					return nil, &Finding{
						Kind:      ViolationDataRace,
						Entry:     entry,
						Message:   fmt.Sprintf("data race (write/write) on `%s` between goroutine %d (%s:%d) and goroutine %d (%s:%d)", shortVarName(inst.Var), g.ID, inst.Loc.File, inst.Loc.Line, lw.GID, lw.Loc.File, lw.Loc.Line),
						File:      inst.Loc.File,
						Line:      inst.Loc.Line,
						OtherFile: lw.Loc.File,
						OtherLine: lw.Loc.Line,
						States:    len(nodes),
						Trace: reconstructTrace(nodes, curIdx, &TraceStep{
							Goroutine: g.ID, Func: g.Func, File: inst.Loc.File, Line: inst.Loc.Line, Action: inst.Source,
						}),
					}, lockWarn
				}
				for rgid, rinfo := range cur.LastReads[inst.Var] {
					if rgid != g.ID && rinfo.Clock > g.VC[rgid] {
						return nil, &Finding{
							Kind:      ViolationDataRace,
							Entry:     entry,
							Message:   fmt.Sprintf("data race (write/read) on `%s` between goroutine %d (%s:%d) and goroutine %d (%s:%d)", shortVarName(inst.Var), g.ID, inst.Loc.File, inst.Loc.Line, rgid, rinfo.Loc.File, rinfo.Loc.Line),
							File:      inst.Loc.File,
							Line:      inst.Loc.Line,
							OtherFile: rinfo.Loc.File,
							OtherLine: rinfo.Loc.Line,
							States:    len(nodes),
							Trace: reconstructTrace(nodes, curIdx, &TraceStep{
								Goroutine: g.ID, Func: g.Func, File: inst.Loc.File, Line: inst.Loc.Line, Action: inst.Source,
							}),
						}, lockWarn
					}
				}
			}
			ns := cur.clone()
			ng := &ns.Goroutines[gi]
			val := evalExpr(inst.Expr, ng.Locals, ns.Shared)
			ns.Shared[inst.Var] = val
			ng.PC++
			ng.VC[ng.ID]++
			if !inst.IsAtomic {
				ns.LastWrite[inst.Var] = &accessInfo{GID: ng.ID, Clock: ng.VC[ng.ID], Loc: inst.Loc}
				ns.LastReads[inst.Var] = make(map[int]accessInfo)
			}
			out = append(out, transition{
				next: ns,
				step: TraceStep{Goroutine: g.ID, Func: g.Func, File: inst.Loc.File, Line: inst.Loc.Line, Action: fmt.Sprintf("%s (-> %d)", inst.Source, val)},
			})

		case OpAtomicLoad:
			ns := cur.clone()
			ng := &ns.Goroutines[gi]
			val := ns.Shared[inst.Var]
			ng.Locals[inst.Dst] = val
			if rel, ok := ns.AtomicRelVC[inst.Var]; ok {
				ng.VC = joinVC(ng.VC, rel)
			}
			ng.VC[ng.ID]++
			ng.PC++
			out = append(out, transition{
				next: ns,
				step: TraceStep{Goroutine: g.ID, Func: g.Func, File: inst.Loc.File, Line: inst.Loc.Line, Action: fmt.Sprintf("%s (= %d)", inst.Source, val)},
			})

		case OpAtomicStore:
			ns := cur.clone()
			ng := &ns.Goroutines[gi]
			val := evalExpr(inst.Expr, ng.Locals, ns.Shared)
			ns.Shared[inst.Var] = val
			ng.VC[ng.ID]++
			ns.AtomicRelVC[inst.Var] = joinVC(ns.AtomicRelVC[inst.Var], ng.VC)
			ng.PC++
			out = append(out, transition{
				next: ns,
				step: TraceStep{Goroutine: g.ID, Func: g.Func, File: inst.Loc.File, Line: inst.Loc.Line, Action: fmt.Sprintf("%s (-> %d)", inst.Source, val)},
			})

		case OpAtomicAdd:
			ns := cur.clone()
			ng := &ns.Goroutines[gi]
			delta := evalExpr(inst.Expr, ng.Locals, ns.Shared)
			newVal := ns.Shared[inst.Var] + delta
			ns.Shared[inst.Var] = newVal
			if inst.Dst != "" {
				ng.Locals[inst.Dst] = newVal
			}
			if rel, ok := ns.AtomicRelVC[inst.Var]; ok {
				ng.VC = joinVC(ng.VC, rel)
			}
			ng.VC[ng.ID]++
			ns.AtomicRelVC[inst.Var] = joinVC(ns.AtomicRelVC[inst.Var], ng.VC)
			ng.PC++
			out = append(out, transition{
				next: ns,
				step: TraceStep{Goroutine: g.ID, Func: g.Func, File: inst.Loc.File, Line: inst.Loc.Line, Action: fmt.Sprintf("%s (-> %d)", inst.Source, newVal)},
			})

		case OpAtomicSwap:
			ns := cur.clone()
			ng := &ns.Goroutines[gi]
			oldVal := ns.Shared[inst.Var]
			newVal := evalExpr(inst.Expr, ng.Locals, ns.Shared)
			ns.Shared[inst.Var] = newVal
			if inst.Dst != "" {
				ng.Locals[inst.Dst] = oldVal
			}
			if rel, ok := ns.AtomicRelVC[inst.Var]; ok {
				ng.VC = joinVC(ng.VC, rel)
			}
			ng.VC[ng.ID]++
			ns.AtomicRelVC[inst.Var] = joinVC(ns.AtomicRelVC[inst.Var], ng.VC)
			ng.PC++
			out = append(out, transition{
				next: ns,
				step: TraceStep{Goroutine: g.ID, Func: g.Func, File: inst.Loc.File, Line: inst.Loc.Line, Action: inst.Source},
			})

		case OpAtomicCAS:
			ns := cur.clone()
			ng := &ns.Goroutines[gi]
			oldExpected := evalExpr(inst.Expr, ng.Locals, ns.Shared)
			newVal := evalExpr(inst.Expr2, ng.Locals, ns.Shared)
			swapped := int64(0)
			if ns.Shared[inst.Var] == oldExpected {
				ns.Shared[inst.Var] = newVal
				swapped = 1
			}
			if inst.Dst != "" {
				ng.Locals[inst.Dst] = swapped
			}
			if rel, ok := ns.AtomicRelVC[inst.Var]; ok {
				ng.VC = joinVC(ng.VC, rel)
			}
			ng.VC[ng.ID]++
			ns.AtomicRelVC[inst.Var] = joinVC(ns.AtomicRelVC[inst.Var], ng.VC)
			ng.PC++
			out = append(out, transition{
				next: ns,
				step: TraceStep{Goroutine: g.ID, Func: g.Func, File: inst.Loc.File, Line: inst.Loc.Line, Action: inst.Source},
			})

		case OpMutexLock:
			mu := ensureMutex(cur, inst.Var)
			if mu.Owner == -1 && len(mu.Readers) == 0 {
				if revLoc, cyclic := ex.recordLockOrder(g.HeldLocks, inst.Var, inst.Loc); cyclic && lockWarn == nil {
					lockWarn = &Finding{
						Kind:      ViolationLockOrderInversion,
						Entry:     entry,
						Message:   fmt.Sprintf("lock-order inversion on `%s` (potential AB/BA deadlock: acquired at %s:%d in opposite order to %s:%d)", shortVarName(inst.Var), inst.Loc.File, inst.Loc.Line, revLoc.File, revLoc.Line),
						File:      inst.Loc.File,
						Line:      inst.Loc.Line,
						OtherFile: revLoc.File,
						OtherLine: revLoc.Line,
						Trace: reconstructTrace(nodes, curIdx, &TraceStep{
							Goroutine: g.ID, Func: g.Func, File: inst.Loc.File, Line: inst.Loc.Line, Action: inst.Source,
						}),
					}
				}
				ns := cur.clone()
				nmu := ensureMutex(ns, inst.Var)
				nmu.Owner = g.ID
				ng := &ns.Goroutines[gi]
				ng.HeldLocks = append(ng.HeldLocks, inst.Var)
				ng.VC = joinVC(ng.VC, nmu.ReleaseVC)
				ng.VC[ng.ID]++
				ng.PC++
				out = append(out, transition{
					next: ns,
					step: TraceStep{Goroutine: g.ID, Func: g.Func, File: inst.Loc.File, Line: inst.Loc.Line, Action: inst.Source},
				})
			}

		case OpMutexUnlock:
			mu := ensureMutex(cur, inst.Var)
			if mu.Owner != g.ID {
				return nil, &Finding{
					Kind:    ViolationPanic,
					Entry:   entry,
					Message: fmt.Sprintf("unlock of unlocked mutex `%s`", shortVarName(inst.Var)),
					File:    inst.Loc.File,
					Line:    inst.Loc.Line,
					States:  len(nodes),
					Trace: reconstructTrace(nodes, curIdx, &TraceStep{
						Goroutine: g.ID, Func: g.Func, File: inst.Loc.File, Line: inst.Loc.Line, Action: inst.Source,
					}),
				}, lockWarn
			}
			ns := cur.clone()
			nmu := ensureMutex(ns, inst.Var)
			nmu.Owner = -1
			ng := &ns.Goroutines[gi]
			ng.VC[ng.ID]++
			nmu.ReleaseVC = joinVC(nmu.ReleaseVC, ng.VC)
			ng.HeldLocks = removeLock(ng.HeldLocks, inst.Var)
			ng.PC++
			out = append(out, transition{
				next: ns,
				step: TraceStep{Goroutine: g.ID, Func: g.Func, File: inst.Loc.File, Line: inst.Loc.Line, Action: inst.Source},
			})

		case OpRWMutexRLock:
			mu := ensureMutex(cur, inst.Var)
			if mu.Owner == -1 {
				ns := cur.clone()
				nmu := ensureMutex(ns, inst.Var)
				nmu.Readers[g.ID]++
				ng := &ns.Goroutines[gi]
				ng.HeldLocks = append(ng.HeldLocks, inst.Var)
				ng.VC = joinVC(ng.VC, nmu.ReleaseVC)
				ng.VC[ng.ID]++
				ng.PC++
				out = append(out, transition{
					next: ns,
					step: TraceStep{Goroutine: g.ID, Func: g.Func, File: inst.Loc.File, Line: inst.Loc.Line, Action: inst.Source},
				})
			}

		case OpRWMutexRUnlock:
			mu := ensureMutex(cur, inst.Var)
			if mu.Readers[g.ID] <= 0 {
				return nil, &Finding{
					Kind:    ViolationPanic,
					Entry:   entry,
					Message: fmt.Sprintf("RUnlock of unlocked RWMutex `%s`", shortVarName(inst.Var)),
					File:    inst.Loc.File,
					Line:    inst.Loc.Line,
					States:  len(nodes),
					Trace: reconstructTrace(nodes, curIdx, &TraceStep{
						Goroutine: g.ID, Func: g.Func, File: inst.Loc.File, Line: inst.Loc.Line, Action: inst.Source,
					}),
				}, lockWarn
			}
			ns := cur.clone()
			nmu := ensureMutex(ns, inst.Var)
			nmu.Readers[g.ID]--
			if nmu.Readers[g.ID] <= 0 {
				delete(nmu.Readers, g.ID)
			}
			ng := &ns.Goroutines[gi]
			ng.VC[ng.ID]++
			nmu.ReleaseVC = joinVC(nmu.ReleaseVC, ng.VC)
			ng.HeldLocks = removeLock(ng.HeldLocks, inst.Var)
			ng.PC++
			out = append(out, transition{
				next: ns,
				step: TraceStep{Goroutine: g.ID, Func: g.Func, File: inst.Loc.File, Line: inst.Loc.Line, Action: inst.Source},
			})

		case OpWGAdd:
			ns := cur.clone()
			wg := ensureWG(ns, inst.Var)
			delta := int(evalExpr(inst.Expr, g.Locals, ns.Shared))
			wg.Count += delta
			if wg.Count < 0 {
				return nil, &Finding{
					Kind:    ViolationPanic,
					Entry:   entry,
					Message: fmt.Sprintf("negative WaitGroup counter on `%s`", shortVarName(inst.Var)),
					File:    inst.Loc.File,
					Line:    inst.Loc.Line,
					States:  len(nodes),
					Trace: reconstructTrace(nodes, curIdx, &TraceStep{
						Goroutine: g.ID, Func: g.Func, File: inst.Loc.File, Line: inst.Loc.Line, Action: inst.Source,
					}),
				}, lockWarn
			}
			ns.Goroutines[gi].PC++
			ns.Goroutines[gi].VC[g.ID]++
			out = append(out, transition{
				next: ns,
				step: TraceStep{Goroutine: g.ID, Func: g.Func, File: inst.Loc.File, Line: inst.Loc.Line, Action: fmt.Sprintf("%s (count=%d)", inst.Source, wg.Count)},
			})

		case OpWGDone:
			ns := cur.clone()
			wg := ensureWG(ns, inst.Var)
			wg.Count--
			if wg.Count < 0 {
				return nil, &Finding{
					Kind:    ViolationPanic,
					Entry:   entry,
					Message: fmt.Sprintf("negative WaitGroup counter on `%s`", shortVarName(inst.Var)),
					File:    inst.Loc.File,
					Line:    inst.Loc.Line,
					States:  len(nodes),
					Trace: reconstructTrace(nodes, curIdx, &TraceStep{
						Goroutine: g.ID, Func: g.Func, File: inst.Loc.File, Line: inst.Loc.Line, Action: inst.Source,
					}),
				}, lockWarn
			}
			ng := &ns.Goroutines[gi]
			ng.VC[ng.ID]++
			wg.DoneVC = joinVC(wg.DoneVC, ng.VC)
			ng.PC++
			out = append(out, transition{
				next: ns,
				step: TraceStep{Goroutine: g.ID, Func: g.Func, File: inst.Loc.File, Line: inst.Loc.Line, Action: fmt.Sprintf("%s (count=%d)", inst.Source, wg.Count)},
			})

		case OpWGWait:
			wg := ensureWG(cur, inst.Var)
			if wg.Count == 0 {
				ns := cur.clone()
				nwg := ensureWG(ns, inst.Var)
				ng := &ns.Goroutines[gi]
				ng.VC = joinVC(ng.VC, nwg.DoneVC)
				ng.VC[ng.ID]++
				ng.PC++
				out = append(out, transition{
					next: ns,
					step: TraceStep{Goroutine: g.ID, Func: g.Func, File: inst.Loc.File, Line: inst.Loc.Line, Action: inst.Source},
				})
			}

		case OpChanClose:
			ch := ensureChan(cur, inst.Var)
			if ch.Closed {
				return nil, &Finding{
					Kind:    ViolationClosedChannel,
					Entry:   entry,
					Message: fmt.Sprintf("close of closed channel `%s`", shortVarName(inst.Var)),
					File:    inst.Loc.File,
					Line:    inst.Loc.Line,
					States:  len(nodes),
					Trace: reconstructTrace(nodes, curIdx, &TraceStep{
						Goroutine: g.ID, Func: g.Func, File: inst.Loc.File, Line: inst.Loc.Line, Action: inst.Source,
					}),
				}, lockWarn
			}
			ns := cur.clone()
			nch := ensureChan(ns, inst.Var)
			nch.Closed = true
			ng := &ns.Goroutines[gi]
			ng.VC[ng.ID]++
			nch.CloseVC = cloneVC(ng.VC)
			ng.PC++
			out = append(out, transition{
				next: ns,
				step: TraceStep{Goroutine: g.ID, Func: g.Func, File: inst.Loc.File, Line: inst.Loc.Line, Action: inst.Source},
			})

		case OpChanSend:
			ch := ensureChan(cur, inst.Var)
			if ch.Closed {
				return nil, &Finding{
					Kind:    ViolationClosedChannel,
					Entry:   entry,
					Message: fmt.Sprintf("send on closed channel `%s`", shortVarName(inst.Var)),
					File:    inst.Loc.File,
					Line:    inst.Loc.Line,
					States:  len(nodes),
					Trace: reconstructTrace(nodes, curIdx, &TraceStep{
						Goroutine: g.ID, Func: g.Func, File: inst.Loc.File, Line: inst.Loc.Line, Action: inst.Source,
					}),
				}, lockWarn
			}
			val := evalExpr(inst.Expr, g.Locals, cur.Shared)
			if ch.Cap > 0 && len(ch.Buf) < ch.Cap {
				ns := cur.clone()
				nch := ensureChan(ns, inst.Var)
				ng := &ns.Goroutines[gi]
				ng.VC[ng.ID]++
				nch.Buf = append(nch.Buf, chanItem{Val: val, SendVC: cloneVC(ng.VC)})
				ng.PC++
				out = append(out, transition{
					next: ns,
					step: TraceStep{Goroutine: g.ID, Func: g.Func, File: inst.Loc.File, Line: inst.Loc.Line, Action: fmt.Sprintf("%s (sent %d)", inst.Source, val)},
				})
			} else if ch.Cap == 0 {
				// Rendezvous with any waiting receiver on the same channel!
				out = append(out, ex.rendezvousSend(cur, gi, inst.Var, val, inst.Loc, inst.Source, -1)...)
			}

		case OpChanRecv:
			ch := ensureChan(cur, inst.Var)
			if len(ch.Buf) > 0 {
				ns := cur.clone()
				nch := ensureChan(ns, inst.Var)
				item := nch.Buf[0]
				nch.Buf = nch.Buf[1:]
				ng := &ns.Goroutines[gi]
				if inst.Dst != "" && inst.Dst != "_" {
					ng.Locals[inst.Dst] = item.Val
				}
				if inst.OkDst != "" && inst.OkDst != "_" {
					ng.Locals[inst.OkDst] = 1
				}
				ng.VC = joinVC(ng.VC, item.SendVC)
				ng.VC[ng.ID]++
				ng.PC++
				out = append(out, transition{
					next: ns,
					step: TraceStep{Goroutine: g.ID, Func: g.Func, File: inst.Loc.File, Line: inst.Loc.Line, Action: fmt.Sprintf("%s (got %d)", inst.Source, item.Val)},
				})
			} else if ch.Closed {
				ns := cur.clone()
				nch := ensureChan(ns, inst.Var)
				ng := &ns.Goroutines[gi]
				if inst.Dst != "" && inst.Dst != "_" {
					ng.Locals[inst.Dst] = 0
				}
				if inst.OkDst != "" && inst.OkDst != "_" {
					ng.Locals[inst.OkDst] = 0
				}
				ng.VC = joinVC(ng.VC, nch.CloseVC)
				ng.VC[ng.ID]++
				ng.PC++
				out = append(out, transition{
					next: ns,
					step: TraceStep{Goroutine: g.ID, Func: g.Func, File: inst.Loc.File, Line: inst.Loc.Line, Action: fmt.Sprintf("%s (closed)", inst.Source)},
				})
			}
			// Note: unbuffered recv waits for rendezvous triggered from sender side.

		case OpSelect:
			var ready []transition
			var defaultCase *SelectCase
			for i := range inst.Cases {
				sc := &inst.Cases[i]
				switch sc.Kind {
				case "default":
					defaultCase = sc
				case "send":
					chName := sc.ChanExpr.Name
					ch := ensureChan(cur, chName)
					if ch.Closed {
						return nil, &Finding{
							Kind:    ViolationClosedChannel,
							Entry:   entry,
							Message: fmt.Sprintf("send on closed channel `%s` in select", shortVarName(chName)),
							File:    sc.Loc.File,
							Line:    sc.Loc.Line,
							States:  len(nodes),
							Trace: reconstructTrace(nodes, curIdx, &TraceStep{
								Goroutine: g.ID, Func: g.Func, File: sc.Loc.File, Line: sc.Loc.Line, Action: sc.Source,
							}),
						}, lockWarn
					}
					val := evalExpr(sc.ValExpr, g.Locals, cur.Shared)
					if ch.Cap > 0 && len(ch.Buf) < ch.Cap {
						ns := cur.clone()
						nch := ensureChan(ns, chName)
						ng := &ns.Goroutines[gi]
						ng.VC[ng.ID]++
						nch.Buf = append(nch.Buf, chanItem{Val: val, SendVC: cloneVC(ng.VC)})
						ng.PC = sc.Target
						ready = append(ready, transition{
							next: ns,
							step: TraceStep{Goroutine: g.ID, Func: g.Func, File: sc.Loc.File, Line: sc.Loc.Line, Action: sc.Source},
						})
					} else if ch.Cap == 0 {
						ready = append(ready, ex.rendezvousSend(cur, gi, chName, val, sc.Loc, sc.Source, sc.Target)...)
					}
				case "recv":
					chName := sc.ChanExpr.Name
					ch := ensureChan(cur, chName)
					if len(ch.Buf) > 0 {
						ns := cur.clone()
						nch := ensureChan(ns, chName)
						item := nch.Buf[0]
						nch.Buf = nch.Buf[1:]
						ng := &ns.Goroutines[gi]
						if sc.RecvDst != "" && sc.RecvDst != "_" {
							ng.Locals[sc.RecvDst] = item.Val
						}
						if sc.RecvOkDst != "" && sc.RecvOkDst != "_" {
							ng.Locals[sc.RecvOkDst] = 1
						}
						ng.VC = joinVC(ng.VC, item.SendVC)
						ng.VC[ng.ID]++
						ng.PC = sc.Target
						ready = append(ready, transition{
							next: ns,
							step: TraceStep{Goroutine: g.ID, Func: g.Func, File: sc.Loc.File, Line: sc.Loc.Line, Action: sc.Source},
						})
					} else if ch.Closed {
						ns := cur.clone()
						nch := ensureChan(ns, chName)
						ng := &ns.Goroutines[gi]
						if sc.RecvDst != "" && sc.RecvDst != "_" {
							ng.Locals[sc.RecvDst] = 0
						}
						if sc.RecvOkDst != "" && sc.RecvOkDst != "_" {
							ng.Locals[sc.RecvOkDst] = 0
						}
						ng.VC = joinVC(ng.VC, nch.CloseVC)
						ng.VC[ng.ID]++
						ng.PC = sc.Target
						ready = append(ready, transition{
							next: ns,
							step: TraceStep{Goroutine: g.ID, Func: g.Func, File: sc.Loc.File, Line: sc.Loc.Line, Action: sc.Source + " (closed)"},
						})
					}
				}
			}
			if len(ready) > 0 {
				out = append(out, ready...)
			} else if defaultCase != nil {
				ns := cur.clone()
				ns.Goroutines[gi].PC = defaultCase.Target
				out = append(out, transition{
					next: ns,
					step: TraceStep{Goroutine: g.ID, Func: g.Func, File: defaultCase.Loc.File, Line: defaultCase.Loc.Line, Action: "select default"},
				})
			}
		}
	}
	return out, nil, lockWarn
}

func (ex *explorer) rendezvousSend(cur *execState, senderIdx int, chName string, val int64, sendLoc Loc, sendSrc string, senderNextPC int) []transition {
	var out []transition
	sg := cur.Goroutines[senderIdx]
	for ri, rg := range cur.Goroutines {
		if ri == senderIdx || rg.Done {
			continue
		}
		rinst := ex.instOf(rg)
		if rinst.Kind == OpChanRecv && rinst.Var == chName {
			ns := cur.clone()
			sng := &ns.Goroutines[senderIdx]
			rng := &ns.Goroutines[ri]
			if rinst.Dst != "" && rinst.Dst != "_" {
				rng.Locals[rinst.Dst] = val
			}
			if rinst.OkDst != "" && rinst.OkDst != "_" {
				rng.Locals[rinst.OkDst] = 1
			}
			merged := joinVC(cloneVC(sng.VC), rng.VC)
			sng.VC = cloneVC(merged)
			rng.VC = cloneVC(merged)
			sng.VC[sng.ID]++
			rng.VC[rng.ID]++
			if senderNextPC >= 0 {
				sng.PC = senderNextPC
			} else {
				sng.PC++
			}
			rng.PC++
			out = append(out, transition{
				next: ns,
				step: TraceStep{
					Goroutine: sg.ID,
					Func:      sg.Func,
					File:      sendLoc.File,
					Line:      sendLoc.Line,
					Action:    fmt.Sprintf("%s <-> g%d (%s) [val=%d]", sendSrc, rg.ID, rinst.Source, val),
				},
			})
		} else if rinst.Kind == OpSelect {
			for _, sc := range rinst.Cases {
				if sc.Kind == "recv" && sc.ChanExpr.Name == chName {
					ns := cur.clone()
					sng := &ns.Goroutines[senderIdx]
					rng := &ns.Goroutines[ri]
					if sc.RecvDst != "" && sc.RecvDst != "_" {
						rng.Locals[sc.RecvDst] = val
					}
					if sc.RecvOkDst != "" && sc.RecvOkDst != "_" {
						rng.Locals[sc.RecvOkDst] = 1
					}
					merged := joinVC(cloneVC(sng.VC), rng.VC)
					sng.VC = cloneVC(merged)
					rng.VC = cloneVC(merged)
					sng.VC[sng.ID]++
					rng.VC[rng.ID]++
					if senderNextPC >= 0 {
						sng.PC = senderNextPC
					} else {
						sng.PC++
					}
					rng.PC = sc.Target
					out = append(out, transition{
						next: ns,
						step: TraceStep{
							Goroutine: sg.ID,
							Func:      sg.Func,
							File:      sendLoc.File,
							Line:      sendLoc.Line,
							Action:    fmt.Sprintf("%s <-> g%d (%s) [val=%d]", sendSrc, rg.ID, sc.Source, val),
						},
					})
				}
			}
		}
	}
	return out
}

func isPureLocal(k OpKind) bool {
	return k == OpNop || k == OpEvalAssign || k == OpBranch || k == OpJump || k == OpMakeChan
}

func (ex *explorer) execLocal(cur *execState, gi int, inst Inst, entry string, nodes []bfsNode, curIdx int) (*execState, TraceStep, *Finding) {
	ns := cur.clone()
	g := &ns.Goroutines[gi]
	step := TraceStep{
		Goroutine: g.ID,
		Func:      g.Func,
		File:      inst.Loc.File,
		Line:      inst.Loc.Line,
		Action:    inst.Source,
	}
	switch inst.Kind {
	case OpNop:
		g.PC++
	case OpEvalAssign:
		val := evalExpr(inst.Expr, g.Locals, ns.Shared)
		if inst.Dst != "" && inst.Dst != "_" {
			g.Locals[inst.Dst] = val
		}
		g.PC++
	case OpBranch:
		cond := evalExpr(inst.Expr, g.Locals, ns.Shared)
		if cond == 0 {
			g.PC = inst.Target
		} else {
			g.PC++
		}
	case OpJump:
		g.PC = inst.Target
	case OpMakeChan:
		capVal := int(evalExpr(inst.Expr, g.Locals, ns.Shared))
		if capVal < 0 {
			return nil, step, &Finding{
				Kind:    ViolationPanic,
				Entry:   entry,
				Message: "makechan: negative buffer size",
				File:    inst.Loc.File,
				Line:    inst.Loc.Line,
				States:  len(nodes),
				Trace:   reconstructTrace(nodes, curIdx, &step),
			}
		}
		ns.Chans[inst.Dst] = &chanState{
			Cap:     capVal,
			CloseVC: make(map[int]int),
		}
		g.PC++
	}
	return ns, step, nil
}

func removeLock(held []string, name string) []string {
	for i := len(held) - 1; i >= 0; i-- {
		if held[i] == name {
			return append(held[:i], held[i+1:]...)
		}
	}
	return held
}

func shortVarName(name string) string {
	if idx := strings.Index(name, "::"); idx >= 0 {
		return name[idx+2:]
	}
	return name
}
