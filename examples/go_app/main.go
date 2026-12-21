package main

import "fmt"

func main() {
	// Call directly into functions compiled from handoff.dg via `go -overlay`.
	RunHandoff()
	expected := ComputeChecksum(10000)

	// Run our native Go worker pool (verified by `danger check`).
	poolTotal := RunWorkerPool(3)
	//danger:invariant poolTotal == 12

	fmt.Printf("verified checksum=%d pool=%d\n", expected, poolTotal)
}
