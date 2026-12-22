package main

import (
	"cmp"
	"encoding/binary"
	"slices"
)

// Only the ordering of live epochs within each clock component matters.
// A join takes maxima, a race compares epochs of one goroutine, and only
// the component owner ticks, from the current maximum. Keep zero fixed.
// Absolute ticks in a loop would otherwise make every lap a fresh state.
type clockRanks map[int][]int

func (s *execState) clockRanks() clockRanks {
	ranks := make(clockRanks, len(s.Goroutines))
	add := func(id, epoch int) {
		if epoch != 0 {
			ranks[id] = append(ranks[id], epoch)
		}
	}
	clock := func(vc map[int]int) {
		for id, epoch := range vc {
			add(id, epoch)
		}
	}
	for _, g := range s.Goroutines {
		clock(g.VC)
	}
	for _, ch := range s.Chans {
		clock(ch.CloseVC)
		for _, item := range ch.Buf {
			clock(item.SendVC)
		}
	}
	for _, mu := range s.Mutexes {
		clock(mu.ReleaseVC)
	}
	for _, wg := range s.WGs {
		clock(wg.DoneVC)
	}
	for _, vc := range s.AtomicRelVC {
		clock(vc)
	}
	for _, w := range s.LastWrite {
		add(w.GID, w.Clock)
	}
	for _, reads := range s.LastReads {
		for id, r := range reads {
			add(id, r.Clock)
		}
	}
	for id, epochs := range ranks {
		slices.Sort(epochs)
		ranks[id] = slices.Compact(epochs)
	}
	return ranks
}

func (r clockRanks) rank(id, epoch int) int {
	if epoch == 0 {
		return 0
	}
	i, found := slices.BinarySearch(r[id], epoch)
	if !found {
		panic("missing live clock epoch")
	}
	return i + 1
}

func sortedKeys[K cmp.Ordered, V any](m map[K]V) []K {
	keys := make([]K, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	slices.Sort(keys)
	return keys
}

// Encode every field in a fixed order. Integers are self-delimiting and
// strings and collections carry lengths, so distinct records cannot be
// confused across field boundaries. Go maps compare the entire key.
func (s *execState) canonicalKey() string {
	ranks := s.clockRanks()
	buf := make([]byte, 0, 128)
	number := func(v int64) { buf = binary.AppendVarint(buf, v) }
	integer := func(v int) { number(int64(v)) }
	text := func(v string) {
		integer(len(v))
		buf = append(buf, v...)
	}
	values := func(m map[string]int64) {
		integer(len(m))
		for _, name := range sortedKeys(m) {
			text(name)
			number(m[name])
		}
	}
	clock := func(vc map[int]int) {
		integer(len(vc))
		for _, id := range sortedKeys(vc) {
			integer(id)
			integer(ranks.rank(id, vc[id]))
		}
	}
	access := func(id int, a accessInfo) {
		integer(id)
		integer(ranks.rank(id, a.Clock))
		text(a.Loc.File)
		integer(a.Loc.Line)
	}

	integer(s.NextGID)
	integer(len(s.Goroutines))
	for _, g := range s.Goroutines {
		integer(g.ID)
		text(g.Func)
		integer(g.PC)
		number(boolToInt(g.Done))
		values(g.Locals)
		integer(len(g.HeldLocks))
		for _, name := range g.HeldLocks {
			text(name)
		}
		clock(g.VC)
	}
	values(s.Shared)
	integer(len(s.Chans))
	for _, name := range sortedKeys(s.Chans) {
		ch := s.Chans[name]
		text(name)
		integer(ch.Cap)
		number(boolToInt(ch.Closed))
		clock(ch.CloseVC)
		integer(len(ch.Buf))
		for _, item := range ch.Buf {
			number(item.Val)
			clock(item.SendVC)
		}
	}
	integer(len(s.Mutexes))
	for _, name := range sortedKeys(s.Mutexes) {
		mu := s.Mutexes[name]
		text(name)
		integer(mu.Owner)
		integer(len(mu.Readers))
		for _, id := range sortedKeys(mu.Readers) {
			integer(id)
			integer(mu.Readers[id])
		}
		clock(mu.ReleaseVC)
	}
	integer(len(s.WGs))
	for _, name := range sortedKeys(s.WGs) {
		wg := s.WGs[name]
		text(name)
		integer(wg.Count)
		clock(wg.DoneVC)
	}
	integer(len(s.AtomicRelVC))
	for _, name := range sortedKeys(s.AtomicRelVC) {
		text(name)
		clock(s.AtomicRelVC[name])
	}
	integer(len(s.LastWrite))
	for _, name := range sortedKeys(s.LastWrite) {
		text(name)
		w := s.LastWrite[name]
		access(w.GID, *w)
	}
	integer(len(s.LastReads))
	for _, name := range sortedKeys(s.LastReads) {
		text(name)
		reads := s.LastReads[name]
		integer(len(reads))
		for _, id := range sortedKeys(reads) {
			access(id, reads[id])
		}
	}
	return string(buf)
}
