package main

import "testing"

func TestHandoffFromDangerModel(t *testing.T) {
	RunHandoff()
	if got := ComputeChecksum(100); got != 5050 {
		t.Fatalf("ComputeChecksum(100) = %d, want 5050", got)
	}
}

func TestWorkerPool(t *testing.T) {
	if got := RunWorkerPool(3); got != 12 {
		t.Fatalf("RunWorkerPool(3) = %d, want 12", got)
	}
}
