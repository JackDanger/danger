// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Maps in the stand-in the files that the guest maps, and finds changes by comparing copies.
#define _GNU_SOURCE
#include "maps.h"
#include "confine.h"
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/param.h>
#include <sys/stat.h>
#include <sys/sysmacros.h>
#include <sys/uio.h>
#include <unistd.h>

enum { PAGE = 4096 };

// A mapping like the guest's, which keeps the file, and a copy of what the guest last had.
static struct view {
  struct view *older;
  struct stat file;
  long number, name, offset, bytes;
  char *now, *told;
  int shared, writable, boxed, gone, stale;
  long held;  // the bytes of pages that the file reaches, as told
} *views;

static int same(const struct view *v, const struct stat *file) {
  return v->file.st_dev == file->st_dev && v->file.st_ino == file->st_ino;
}

static struct view *numbered(long number) {
  struct view *v = views;
  while (v->gone || v->number != number) v = v->older;
  return v;
}

// Shared zeros, also from /dev/zero, count as a file on device 0.
static long name(const long *a) {
  static long names;
  enum { ABOVE_4G = 0x80, HUGE_SIZES = 31 << MAP_HUGE_SHIFT };
  enum { VALID = MAP_SHARED_VALIDATE | MAP_FIXED | MAP_ANONYMOUS | MAP_32BIT | ABOVE_4G
                 | MAP_GROWSDOWN | MAP_DENYWRITE | MAP_EXECUTABLE | MAP_LOCKED | MAP_NORESERVE
                 | MAP_POPULATE | MAP_NONBLOCK | MAP_STACK | MAP_HUGETLB | MAP_SYNC | HUGE_SIZES };
  if ((a[3] & MAP_TYPE) == MAP_SHARED_VALIDATE && a[3] & ~VALID) return -EOPNOTSUPP;
  long kind = a[3] & (MAP_TYPE | MAP_NORESERVE | MAP_ANONYMOUS | MAP_SYNC);
  long bytes = roundup(a[1], PAGE), offset = kind & MAP_ANONYMOUS ? 0 : a[5];
  long now = perform(SYS_mmap, (long[6]){0, a[1], a[2], kind, a[4], a[5]});
  if (now < 0) return now;
  char *told = calloc(bytes, 1);
  if (told == NULL) return munmap((char *)now, bytes), -ENOMEM;
  struct view *v = malloc(sizeof *v);
  *v = (struct view){views, {0}, a[0], ++names, offset, bytes, (char *)now, told,
                     .shared = kind & MAP_SHARED};
  struct stat zeros = {.st_ino = names, .st_mode = S_IFREG, .st_size = bytes};
  if (kind & MAP_ANONYMOUS) v->file = zeros, v->held = bytes;
  else must(fstat(a[4], &v->file) == 0, "mapping a file");
  char link[40];
  sprintf(link, "/proc/thread-self/fd/%d", (int)a[4]);
  v->boxed = in_box(link);
  v->writable = v->shared && mprotect(v->now, bytes, PROT_READ | PROT_WRITE) == 0;
  if (!v->writable) mprotect(v->now, bytes, PROT_READ);
  else if (S_ISCHR(v->file.st_mode) && v->file.st_rdev == makedev(1, 5)) v->file = zeros;
  for (struct view *w = views; w; w = w->older)
    if (S_ISREG(v->file.st_mode) && same(w, &v->file))
      v->name = w->name, w->stale |= w->file.st_size != v->file.st_size, w->file = v->file;
  views = v;
  return v->name;
}

// More of the file of `old`. It is empty if there is no room, as the guest may get none either.
static void grow(long number, const struct view *old, long offset, long bytes) {
  long skip = offset - old->offset, keep = MREMAP_MAYMOVE | MREMAP_DONTUNMAP;
  long copy = perform(SYS_mremap, (long[6]){(long)old->now, PAGE, PAGE, keep});
  must(copy > 0, "growing a mapping");
  long now = perform(SYS_mremap, (long[6]){copy, PAGE, skip + bytes, MREMAP_MAYMOVE});
  if (now < 0) now = copy, skip = PAGE, bytes = 0;
  munmap((char *)now, skip);
  struct view *v = malloc(sizeof *v);
  *v = (struct view){views, old->file, number, old->name, offset, bytes, (char *)now + skip,
                     calloc(bytes, 1), old->shared, old->writable, .boxed = old->boxed};
  views = v;
}

static int placed_shared(const struct view *v) { return v->shared && v->number >= 0; }

static int shows(const struct view *v, long name, long offset, long bytes) {
  return v->name == name && placed_shared(v) && v->offset <= offset
         && offset + bytes <= v->offset + v->bytes;
}

void locate(long *place) {
  const long *a = (long *)*place;
  struct view *v = a ? views : NULL;
  while (v && !shows(v, a[0], a[1], 4)) v = v->older;
  *place = v ? (long)v->now + a[1] - v->offset : 0;
}

static int covered(const struct view *v) {
  for (struct view *w = views; w; w = w->older)
    if (w != v && shows(w, v->name, v->offset, v->bytes)) return 1;
  return 0;
}

// A shared mapping gets the pages that the guest already has.
static long place(struct view *v, long number) {
  for (struct view *w = views; w && v->shared; w = w->older)
    for (long at = 0; at < v->bytes; at += PAGE) {
      if (!shows(w, v->name, v->offset + at, PAGE)) continue;
      char *had = w->told + v->offset + at - w->offset;
      if (memcmp(v->told + at, had, PAGE) != 0) memcpy(v->told + at, had, PAGE);
    }
  v->number = number;
  return v->shared && !v->writable;
}

// The guest keeps the pages of a shared mapping for as long as the name is in use.
static void let_go(struct view *old) {
  long name = old->name, used = 0;
  old->gone = 1;
  for (struct view *v = views; v; v = v->older) used |= v->name == name && !v->gone;
  for (struct view **link = &views, *v; (v = *link);) {
    if (v->name != name || !v->gone || (used && placed_shared(v) && !covered(v))) link = &v->older;
    else *link = v->older, munmap(v->now, v->bytes), free(v->told), free(v);
  }
}

static void keep(const long *numbers, long count) {
  for (struct view *v = views; v;) {
    int kept = v->gone;
    for (long i = 0; i < count; i++) kept |= v->number == numbers[i];
    if (kept) v = v->older;
    else let_go(v), v = views;
  }
}

// The length of the rest, the name, and an offset with bytes or a new size with none.
static char *put(char *out, long name, long offset, const char *bytes, long count) {
  out = mempcpy(out, (long[3]){16 + count, name, offset}, 24);
  return mempcpy(out, bytes, count);
}

// Puts the part of the page that differs from what was told. Shared mappings are told as one.
static char *tell(char *out, struct view *v, long at, const char *page) {
  char *told = v->told + at;
  long low = 0, high = PAGE - 1;
  while (low < high && page[low] == told[low]) low++;
  while (low < high && page[high] == told[high]) high--;
  long offset = v->offset + at + low, count = high + 1 - low;
  memcpy(told + low, page + low, count);
  for (struct view *w = views; w; w = w->older)
    if (w != v && shows(w, v->name, offset, count))
      memcpy(w->told + offset - w->offset, told + low, count);
  return put(out, v->name, offset, told + low, count);
}

static int reaches(const struct view *v, long at) {
  return madvise(v->now + at, PAGE, MADV_POPULATE_READ) == 0 || errno != EFAULT;
}

static long extent(const struct view *v) {
  return MAX(0, MIN(roundup(v->file.st_size, PAGE) - v->offset, v->bytes));
}

// Another process may have resized the file.
static void measure(struct view *v) {
  long old = extent(v), held = old;
  while (held > 0 && !reaches(v, held - PAGE)) held -= PAGE;
  while (held < v->bytes && reaches(v, held)) held += PAGE;
  for (struct view *w = views; w && held != old; w = w->older)
    if (w->name == v->name) w->stale = 1, w->file.st_size = v->offset + held;
}

// No guest can change it, and it may be large.
static int foreign(const struct view *v) { return !v->boxed && !v->writable; }

// Copies first, so that a file which a guest shrinks meanwhile counts as changed, without a fault.
static int differs(const struct view *v) {
  static char part[64 * PAGE];
  if (foreign(v)) return memcmp(v->now, v->told, extent(v)) != 0;
  for (long at = 0, count; (count = MIN(extent(v) - at, (long)sizeof part)) > 0; at += count) {
    struct iovec to = {part, count}, from = {v->now + at, count};
    if (process_vm_readv(getpid(), &to, 1, &from, 1, 0) != count
        || memcmp(part, v->told + at, count) != 0) return 1;
  }
  return 0;
}

// The last page may hold bytes past the end of the file.
static long read_for(struct view *v, char *out, long room) {
  must(v->bytes && v->told, "growing a mapping");
  measure(v);
  long count = MAX(0, MIN(room, extent(v) - v->held));
  memcpy(v->told + v->held, memcpy(out, v->now + v->held, count), count);
  v->held += count;
  return count;
}

// Other mappings learn of it from the next report.
static long store(long name, long offset, const char *page, char *out) {
  struct view *w = NULL;
  for (struct view *v = views; v; v = v->older)
    if (shows(v, name, offset, PAGE) && offset < MIN(v->offset + v->held, v->file.st_size)
        && (!w || v->writable)) w = v;
  long at = w ? offset - w->offset : 0;
  if (!w || memcmp(page, w->told + at, PAGE) == 0 || !reaches(w, at)) return 0;
  if (!w->writable) return -EACCES;
  for (long i = 0; i < PAGE; i++)
    if (page[i] != w->told[at + i]) w->now[at + i] = page[i];
  for (struct view *v = views; v; v = v->older) v->stale |= v->name == name && v != w;
  return tell(out, w, at, page) - out;
}

static long punch(const struct view *v, long offset, long bytes) {
  for (struct view *w = views; w; w = w->older) w->stale |= w->name == v->name;
  return madvise(v->now + offset - v->offset, bytes, MADV_REMOVE) ? -errno : 0;
}

static char *report(char *full, char *out) {
  for (struct view *v = views; v && out < full; v = v->older) {
    if (!v->stale || v->number < 0) continue;
    measure(v);
    long size = v->file.st_size, held = extent(v);
    if (held < v->held) out = put(out, v->name, size, "", 0), v->held = held;
    for (long at = 0; at < held; at += PAGE) {
      if (out >= full) return out;
      if (memcmp(v->now + at, v->told + at, PAGE) != 0) out = tell(out, v, at, v->now + at);
    }
    if (held > v->held) out = put(out, v->name, size, "", 0), v->held = held;
    v->stale = 0;
  }
  return out;
}

int keep_maps(long number, const long *a, long *result) {
  *result = 0;
  if (number == NAME) *result = name(a);
  else if (number == READ) *result = read_for(numbered(a[0]), (char *)a[1], a[2]);
  else if (number == GROW) grow(a[0], numbered(a[1]), ((long *)a[2])[0], ((long *)a[2])[1]);
  else if (number == LET_GO) for (long i = 0; i < a[1]; i++) let_go(numbered(((long *)a[0])[i]));
  else if (number == KEEP) keep((long *)a[2], a[0]);
  else if (number == PLACE && a[1] < 0) let_go(numbered(a[0]));
  else if (number == PLACE) *result = place(numbered(a[0]), a[1]);
  else if (number == STORE) *result = store(a[0], a[1], (char *)a[2], (char *)a[3]);
  else if (number == PUNCH) *result = punch(numbered(a[0]), a[1], a[2]);
  else if (number == REPORT) *result = (long)report((char *)a[2] - 2 * PAGE, (char *)a[3]) - a[3];
  else return 0;
  return 1;
}

static int mapped(int folder, long path) {
  struct stat file;
  struct view *v = fstatat(folder, (char *)path, &file, AT_EMPTY_PATH) == 0 ? views : NULL;
  while (v && !same(v, &file)) v = v->older;
  return v != NULL;
}

int may_shorten(long number, const long *a) {
  switch (number) {
  case SYS_ftruncate: case SYS_fallocate: return mapped(a[0], (long)"");
  case SYS_truncate: case SYS_open: case SYS_creat: return mapped(AT_FDCWD, a[0]);
  case SYS_openat: case SYS_openat2: return mapped(a[0], a[1]);
  default: return 0;
  }
}

// The file that a call may have changed.
static int target(long number, const long *a, long result, struct stat *file) {
  switch (number) {
  case SYS_write: case SYS_pwrite64: case SYS_writev: case SYS_pwritev: case SYS_pwritev2:
  case SYS_sendfile: case SYS_ftruncate: case SYS_fallocate: case SYS_ioctl:
    return fstat(a[0], file) == 0;
  case SYS_splice: case SYS_copy_file_range: return fstat(a[2], file) == 0;
  case SYS_open: case SYS_creat: case SYS_openat: case SYS_openat2: return fstat(result, file) == 0;
  case SYS_truncate: return result == 0 && stat((char *)a[0], file) == 0;
  default: return 0;
  }
}

int note_change(long number, const long *a, long result) {
  struct stat file;
  int found = views && target(number, a, result, &file) && S_ISREG(file.st_mode), any = 0;
  int looks = number != READ && number != STORE && number != REPORT;
  for (struct view *v = views; v; v = v->older) {
    if (found && same(v, &file)) v->stale = 1, v->file = file;
    int watched = (v->shared || v->boxed) && v->number >= 0 && S_ISREG(v->file.st_mode);
    if (looks && watched && !v->stale && !(foreign(v) && number == SYS_clock_gettime))
      measure(v), v->stale |= differs(v);
    any |= v->stale && v->number >= 0;
  }
  return any;
}
