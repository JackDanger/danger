-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import X86Run.Boot.Main
import X86Run.Run.Main

/-! `x86-run [OPTIONS] PROGRAM ARGS` runs a Linux program on the model, and
`x86-run --boot KERNEL [OPTIONS]` boots a kernel. -/
open X86.User.Runner

def usage : String := "usage: x86-run [OPTIONS] PROGRAM ARGS
  --box DIR      the folder in which the program may write (default: none)
  --seed N       the seed of scheduling, addresses, random bytes and undefined results (default: 1)
  --stack N      the stack limit in MiB (default: 8)
  --threads N    the most threads and vfork children that a process has at a time (default: 64)
  --cpus N       how many processors sched_getaffinity reports (default: 4, at most 8192)
  --net          let the program open sockets to other programs
  --chip         give undefined results as measured on this kind of processor
  --amx          offer the AMX instructions, if this processor has them
  --count        print the number of steps of the first process at its end
" ++ X86.Boot.usage

def main : List String → IO Unit
  | "--boot" :: args => X86.Boot.main args
  | args => runCommand usage (Options.parse {} args)
