package main

import (
	"fmt"
	"sync"
	"sync/atomic"
)

func main() {
	var count atomic.Uint64
	var wg sync.WaitGroup
	for i := 0; i < 2; i++ {
		wg.Add(1)
		go func(i int) {
			defer wg.Done()
			for n := 0; n < 2_000_000; n++ {
				count.Add(1)
			}
			fmt.Printf("worker %d observed %d\n", i, count.Load())
		}(i)
	}
	wg.Wait()
}
