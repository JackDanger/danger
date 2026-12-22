package main

import (
	"fmt"
	"strings"
	"testing"
)

func TestCallChainCantHidePanicOrStateCutoff(t *testing.T) {
	const chain = `package main
type Box struct{}
func (b Box) crash() { panic("deep") }
func a() { b() }
func b() { c() }
func c() { d() }
func d() { e() }
func main() { go func(){}(); a() }
func worker() { panic("deep") }
func e() { %s }
`
	for _, call := range []string{
		`panic("deep")`,
		`var b Box; b.crash()`,
		`var b Box; go b.crash()`,
		`go worker()`,
	} {
		r := checkJSON(t, fmt.Sprintf(chain, call), "--entry", "main")
		if r.Outcome != "fail" || r.ExitCode != 1 || r.Verdict == nil || *r.Verdict != "panic" {
			t.Fatalf("%s: %+v", call, r)
		}
	}
	r := checkJSON(t, fmt.Sprintf(chain, "for i := 0; i < 41000; i++ { _ = i }"), "--entry", "main", "--max-states", "10")
	if r.Outcome != "incomplete" || r.States != 10 || r.ExitCode != 2 || r.Verdict != nil {
		t.Fatalf("missed nested loop: %+v", r)
	}
}

func TestReachableRecursiveCallsAreIncomplete(t *testing.T) {
	for _, body := range []string{"loop()", "go loop()", "go func() { loop() }()", "defer loop()", "other()"} {
		src := "package main\nfunc main() { loop() }\nfunc other() { loop() }\nfunc loop() {\n" + body + "\n}\n"
		r := checkJSON(t, src, "--entry", "main")
		site := "main.go:5"
		if body == "other()" {
			site = "main.go:3"
		}
		if r.Outcome != "incomplete" || r.ExitCode != 2 || r.Verdict != nil ||
			len(r.Entries) != 1 || !strings.Contains(r.Entries[0].Reason, site+": recursive call to loop") {
			t.Fatalf("%s: %+v", body, r)
		}
	}
	const safe = `package main
func loop() { loop() }
func id(i int) int { return i }
func main() { if false { loop() }; _ = id(id(2)); _ = id(3) }
`
	if r := checkJSON(t, safe); r.Outcome != "pass" {
		t.Fatalf("calls outside the active path: %+v", r)
	}
}

func TestExpansionBudgetRefusesPartialModels(t *testing.T) {
	// Each helper body spans exactly 8192 bytes, including braces.
	body := "package main\nfunc helper() {" + strings.Repeat(" ", 8190) + "}\nfunc main() {"
	at := body + strings.Repeat("helper();", 1024)
	if r := checkJSON(t, at+"}"); r.Outcome != "pass" {
		t.Fatalf("at byte budget: %+v", r)
	}
	var depth strings.Builder
	depth.WriteString("package main\nfunc main(){ f0() }\n")
	for i := 0; i < 511; i++ {
		fmt.Fprintf(&depth, "func f%d(){ f%d() }\n", i, i+1)
	}
	depth.WriteString("func f511(){}\n")
	for _, src := range []string{at + "helper()}", depth.String()} {
		r := checkJSON(t, src)
		if r.Outcome != "error" || r.Verdict != nil || r.ExitCode != 2 ||
			r.Error == nil || !strings.Contains(*r.Error, "Go call expansion budget exhausted") {
			t.Fatalf("over budget: %+v", r)
		}
	}
}
