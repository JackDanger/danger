// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// What the stand-in process may do to the host.
#include <sys/syscall.h>

enum { FAILED = 125 };

// Ends the process with a message and status FAILED, unless ok.
void must(int ok, const char *what);

// Leaves the right to read and lock files, to write in the folder if one is named, and to use
// open descriptors. Of /dev only null, full, zero, random, urandom and shm stay. With net,
// sockets may reach other programs. /proc/self/exe will name the file, and the stack limit is set.
// The guest is told of cpus processors. Call before starting threads.
void confine(const char *folder, const char *file, long stack, int net, int cpus);

// The link in /proc leads to a file in the folder, or to a memfd.
int in_box(const char *link);

// Makes a call. An error is negative.
long perform(long number, const long *args);

// Works in a thread with a copy of the descriptors, so that the guest's numbers stay free.
long apart(long (*work)(const long *), const long *args);

// The guest's own calls with these numbers are not passed on.
enum {
  FETCH = SYS_fork,         // a path to run, room for its bytes, their count and an offset
  CHOOSE = SYS_arch_prctl,  // the path of the caller's next program
  LIST = SYS_rt_sigreturn,  // room for the descriptors that a new program keeps, and their most
  BECOME = SYS_execve,      // those, and how many: the change of program outside memory
  SHOW = SYS_vfork,         // the text of a file to open, its size and the flags
  REAP = SYS_rt_sigaction,  // the handler and flags for SIGCHLD
};

// A signal for a thread of a guest has the thread as its error, and this code for SI_TKILL.
enum { AIMED = -8 };

// Makes or refuses one of these, or a call that Signature.external lists.
long answer(long number, const long *args);
