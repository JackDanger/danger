package main

import (
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
)

// Go before 1.24 passes virtual source names to vet. Give vet a private
// configuration with the same backing files the compiler has already read.
// Only GoFiles changes. Preserve all other fields, including unfamiliar ones.
func overlayVetConfig(overlay, config string) (string, error) {
	var sources struct{ Replace map[string]string }
	data, err := os.ReadFile(overlay)
	if err != nil {
		return "", err
	}
	if err := json.Unmarshal(data, &sources); err != nil {
		return "", err
	}
	data, err = os.ReadFile(config)
	if err != nil {
		return "", err
	}
	var fields map[string]json.RawMessage
	if err := json.Unmarshal(data, &fields); err != nil {
		return "", err
	}
	var files []string
	if err := json.Unmarshal(fields["GoFiles"], &files); err != nil {
		return "", err
	}
	changed := false
	for i, file := range files {
		if actual, ok := sources.Replace[file]; ok {
			files[i] = actual
			changed = true
		}
	}
	if !changed {
		return "", nil
	}
	fields["GoFiles"], err = json.Marshal(files)
	if err != nil {
		return "", err
	}
	tmp, err := os.CreateTemp(filepath.Dir(config), "danger-vet-*.cfg")
	if err != nil {
		return "", err
	}
	err = json.NewEncoder(tmp).Encode(fields)
	if closeErr := tmp.Close(); err == nil {
		err = closeErr
	}
	if err != nil {
		os.Remove(tmp.Name())
		return "", err
	}
	return tmp.Name(), nil
}

// The -toolexec prefix may include the caller's own tool and its arguments.
// Forward the entire chain, including version probes, with its original I/O.
func runOverlayTool(overlay string, args []string) int {
	last := len(args) - 1
	if filepath.Base(args[last]) == "vet.cfg" {
		config, err := overlayVetConfig(overlay, args[last])
		if err != nil {
			fmt.Fprintln(os.Stderr, "danger: preparing Go vet overlay:", err)
			return 1
		}
		if config != "" {
			defer os.Remove(config)
			args[last] = config
		}
	}
	cmd := exec.Command(args[0], args[1:]...)
	cmd.Stdin, cmd.Stdout, cmd.Stderr = os.Stdin, os.Stdout, os.Stderr
	if err := cmd.Run(); err != nil {
		if exit, ok := err.(*exec.ExitError); ok {
			return exit.ExitCode()
		}
		fmt.Fprintln(os.Stderr, "danger: running Go tool:", err)
		return 1
	}
	return 0
}
