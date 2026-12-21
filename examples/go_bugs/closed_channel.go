package main

import "sync"

// Send on closed channel panic: one goroutine sends while another closes `ch`.
func main() {
	ch := make(chan int, 2)
	var wg sync.WaitGroup
	wg.Add(2)
	go func() {
		defer wg.Done()
		ch <- 42
	}()
	go func() {
		defer wg.Done()
		close(ch)
	}()
	wg.Wait()
}
