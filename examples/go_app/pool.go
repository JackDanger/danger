package main

import "sync"

// RunWorkerPool processes jobs across two worker goroutines and returns the total sum.
func RunWorkerPool(n int) int {
	jobs := make(chan int, 4)
	results := make(chan int, 4)
	var wg sync.WaitGroup

	for w := 0; w < 2; w++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for j := range jobs {
				results <- j * 2
			}
		}()
	}

	for i := 1; i <= n; i++ {
		jobs <- i
	}
	close(jobs)
	wg.Wait()
	close(results)

	total := 0
	for r := range results {
		total += r
	}
	return total
}
