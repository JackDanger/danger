// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The files that the guest has mapped. Callers take turns.
#include <sys/syscall.h>

// The guest's own calls with these numbers are not passed on. A mapping has a negative number
// until it is placed. Bytes of files are given as in put().
enum {
  NAME = SYS_mmap,       // a number, then the arguments of mmap after the address
  GROW = SYS_brk,        // a number, that of a mapping of the file, and an offset with a size
  READ = SYS_mremap,     // a number, room and its size
  LET_GO = SYS_munmap,   // numbers, and how many
  KEEP = SYS_pause,      // how many, one unused, and the numbers: let go of the others
  PLACE = SYS_mprotect,  // the old and the new number; gives 1 if it can never be writable
  STORE = SYS_madvise,   // a name, an offset, the guest's page, and room for what it changed
  PUNCH = SYS_mlock,     // a number, an offset and a size: make a hole
  REPORT = SYS_mincore,  // two unused, the end and the start of room for changes to files
};

// Answers the request if it is one of these. An error is negative.
int keep_maps(long number, const long *args, long *result);

// Replaces a pointer to a name and an offset, unless it is null, by the address of those bytes.
void locate(long *place);

// The call may cut pages off a mapped file, so it must not run beside these functions.
int may_shorten(long number, const long *args);

// After any call: there may be changes to report.
int note_change(long number, const long *args, long result);
