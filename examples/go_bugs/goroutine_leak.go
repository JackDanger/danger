package main

// Goroutine leak: the receiver only reads once and returns, leaving the sender blocked forever.
func main() {
	ch := make(chan int)
	go func() {
		ch <- 1
		ch <- 2
	}()
	_ = <-ch
}
