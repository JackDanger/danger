package main

import "sync"

// Lock-order inversion deadlock: goroutine 1 locks muA then muB; goroutine 2 locks muB then muA.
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
