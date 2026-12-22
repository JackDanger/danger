package main

import "sync"

// Lost-update data race: two goroutines increment `count` without a mutex or atomic.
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
