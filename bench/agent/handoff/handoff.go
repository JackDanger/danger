package main

import (
	"fmt"
	"sync"
	"sync/atomic"
)

const items = 200_000

func main() {
	var slot atomic.Uint64
	var ready atomic.Bool
	var wg sync.WaitGroup
	wg.Add(2)
	go func() {
		defer wg.Done()
		for i := uint64(1); i <= items; i++ {
			for ready.Load() {
			}
			slot.Store(i)
			ready.Store(true)
		}
	}()
	go func() {
		defer wg.Done()
		var sum uint64
		for i := 1; i <= items; i++ {
			for !ready.Load() {
			}
			sum += slot.Load()
			ready.Store(false)
		}
		fmt.Println("sum", sum)
	}()
	wg.Wait()
}
