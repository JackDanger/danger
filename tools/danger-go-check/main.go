package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"math"
	"os"
	"strconv"
	"strings"
)

func main() {
	os.Exit(run(os.Args[1:]))
}

func run(args []string) int {
	if len(args) >= 3 && args[0] == "--overlay-vet" {
		return runOverlayTool(args[1], args[2:])
	}
	fs := flag.NewFlagSet("danger-go-check", flag.ContinueOnError)
	jsonOut := fs.Bool("json", false, "emit JSON report")
	// Validate after parsing, so --json works on either side of a bad limit.
	var limit *string
	fs.Func("max-states", "maximum distinct states per entry function (default unlimited)", func(value string) error {
		limit = &value
		return nil
	})
	entryFilter := fs.String("entry", "", "check only a specific function name")
	verbose := fs.Bool("verbose", false, "verbose output")

	if err := fs.Parse(args); err != nil {
		return emitError(*jsonOut, ".", err.Error())
	}
	target := "."
	if fs.NArg() > 0 {
		target = normalizeGoTarget(fs.Arg(0))
	}

	if fs.NArg() > 1 {
		return emitError(*jsonOut, target, "expected flags followed by at most one Go target")
	}
	maxStates := math.MaxInt
	if limit != nil {
		n, err := strconv.ParseInt(*limit, 0, strconv.IntSize)
		if err != nil || n <= 0 {
			return emitError(*jsonOut, target, "--max-states needs a positive integer")
		}
		maxStates = int(n)
	}

	models, err := extractTarget(target)
	if err != nil {
		return emitError(*jsonOut, target, err.Error())
	}

	report := CheckReport{
		Version:  1,
		Command:  "check",
		Kind:     "go_check",
		Input:    target,
		Explorer: "go-local",
		Outcome:  "pass",
		Entries:  []EntryReport{},
	}

	totalStates := 0
	anyFail := false
	anyIncomplete := false
	firstKind := ""

	for _, prog := range models {
		entries := prog.Entries
		if *entryFilter != "" {
			if _, ok := prog.Funcs[*entryFilter]; ok {
				entries = []string{*entryFilter}
			} else {
				entries = nil
			}
		}
		for _, entry := range entries {
			er := exploreEntry(prog, entry, maxStates)
			totalStates += er.States
			report.Entries = append(report.Entries, er)
			switch er.Outcome {
			case "fail":
				anyFail = true
				if firstKind == "" && er.Finding != nil {
					firstKind = string(er.Finding.Kind)
				}
			case "incomplete":
				anyIncomplete = true
			}
		}
	}

	report.States = totalStates
	if anyFail {
		report.Outcome = "fail"
		report.ExitCode = 1
		v := firstKind
		report.Verdict = &v
	} else if anyIncomplete {
		report.Outcome = "incomplete"
		report.ExitCode = 2
	} else {
		report.Outcome = "pass"
		report.ExitCode = 0
		v := "pass"
		report.Verdict = &v
	}

	if *jsonOut {
		enc, _ := json.Marshal(report)
		fmt.Println(string(enc))
		return report.ExitCode
	}

	if len(report.Entries) == 0 {
		fmt.Printf("No concurrent Go entry points found in %s.\n", target)
		fmt.Println("RESULT: PASS, 0 states")
		return 0
	}

	for _, er := range report.Entries {
		switch er.Outcome {
		case "pass":
			if *verbose || len(report.Entries) > 0 {
				fmt.Printf("  PASS  %s (%s:%d)  %d states\n", er.Entry, er.File, er.Line, er.States)
			}
		case "incomplete":
			reason := er.Reason
			if reason == "" {
				reason = "increase --max-states"
			}
			fmt.Printf("  INCOMPLETE  %s (%s:%d)  stopped after %d states (%s)\n", er.Entry, er.File, er.Line, er.States, reason)
		case "fail":
			f := er.Finding
			fmt.Printf("  FAIL  %s (%s:%d)  %s\n", er.Entry, f.File, f.Line, strings.ToUpper(string(f.Kind)))
			fmt.Printf("        %s\n", f.Message)
			if len(f.Trace) > 0 {
				fmt.Println("        Counterexample trace:")
				for _, st := range f.Trace {
					fmt.Printf("          %2d. [g%d %s] %s:%d  %s\n", st.Step, st.Goroutine, st.Func, st.File, st.Line, st.Action)
				}
			}
		}
	}

	switch report.Outcome {
	case "pass":
		fmt.Printf("RESULT: PASS, %d states\n", totalStates)
	case "fail":
		fmt.Printf("RESULT: FAIL, %d states\n", totalStates)
	default:
		fmt.Printf("RESULT: INCOMPLETE, %d states\n", totalStates)
	}
	return report.ExitCode
}

func normalizeGoTarget(raw string) string {
	switch raw {
	case "", "...", "./...", ".\\...":
		return "."
	}
	if strings.HasSuffix(raw, "/...") {
		trimmed := strings.TrimSuffix(raw, "/...")
		if trimmed == "" {
			return "."
		}
		return trimmed
	}
	if strings.HasSuffix(raw, "\\...") {
		trimmed := strings.TrimSuffix(raw, "\\...")
		if trimmed == "" {
			return "."
		}
		return trimmed
	}
	return raw
}

func emitError(jsonOut bool, target, msg string) int {
	if jsonOut {
		r := CheckReport{
			Version:  1,
			Command:  "check",
			Kind:     "go_check",
			Input:    target,
			Explorer: "go-local",
			Outcome:  "error",
			ExitCode: 2,
			Error:    &msg,
			Entries:  []EntryReport{},
		}
		enc, _ := json.Marshal(r)
		fmt.Println(string(enc))
	} else {
		fmt.Fprintf(os.Stderr, "error: %s\n", msg)
	}
	return 2
}
