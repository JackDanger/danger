package main

import (
	"fmt"
	"sync"
	"sync/atomic"
)

const n = 20_000_000

func digest(start uint64) uint64 {
	h := start
	for j := uint64(0); j < n; j++ {
		h = h*16777619 ^ (start + j)
	}
	return h % 1000000007
}
func main() {
	var combined atomic.Uint64
	var wg sync.WaitGroup
	for i := uint64(0); i < 2; i++ {
		wg.Add(1)
		go func(i uint64) {
			defer wg.Done()
			part := digest(i * n)
			combined.Add(part)
			fmt.Printf("worker %d digest %d observed %d\n", i, part, combined.Load())
		}(i)
	}
	wg.Wait()
}
