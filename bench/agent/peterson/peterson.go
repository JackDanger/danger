package main

import (
	"fmt"
	"sync"
	"sync/atomic"
)

func main() {
	var flag [2]atomic.Bool
	var turn atomic.Uint64
	var wg sync.WaitGroup
	for i := 0; i < 2; i++ {
		wg.Add(1)
		go func(i int) {
			defer wg.Done()
			for n := 0; n < 200_000; n++ {
				flag[i].Store(true)
				turn.Store(uint64(1 - i))
				for flag[1-i].Load() && turn.Load() != uint64(i) {
				}
				flag[i].Store(false)
			}
			fmt.Printf("worker %d entered the critical section 200000 times\n", i)
		}(i)
	}
	wg.Wait()
}
