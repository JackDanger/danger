-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Lake
open Lake DSL

package «x86-run»

require «x86-user» from "../x86-user/lean"

-- Lean links these files against the glibc 2.26 that it ships, so they call nothing newer. They also
-- avoid `atoi`, `strtol` and `scanf`, which newer headers redirect to newer functions.
def compile (pkg : Package) (name : String) : FetchM (Job System.FilePath) := do
  let source ← inputTextFile (pkg.dir / s!"{name}.c")
  let headers ← #["confine.h", "maps.h", "timers.h"].mapM fun (h : String) =>
    inputTextFile (pkg.dir / h)
  let header := Job.collectArray headers
  let paths := #["-isystem", (← getLeanIncludeDir).toString]
  let flags := #["-O2", "-fPIC", "-Wall", "-Wextra", "-Werror"]
  buildO (pkg.buildDir / s!"{name}.o") (source.zipWith (fun s _ => s) header) paths flags "cc"
    getLeanTrace

target host.o pkg : System.FilePath := compile pkg "host"

target confine.o pkg : System.FilePath := compile pkg "confine"

target maps.o pkg : System.FilePath := compile pkg "maps"

target timers.o pkg : System.FilePath := compile pkg "timers"

@[default_target]
lean_lib X86Run where
  globs := #[.submodules `X86Run]

@[default_target]
lean_exe «x86-run» where
  root := `X86Run
  moreLinkObjs := #[host.o, confine.o, maps.o, timers.o]
