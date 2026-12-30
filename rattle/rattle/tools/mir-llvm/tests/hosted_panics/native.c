#include <stdlib.h>
typedef int (*callback)(int);
int native_add(int x) { return x * 3 + 1; }
int native_call(callback f, int x) { return f(x) + 1; }
static int compare(const void *a, const void *b) { return *(const int *)a - *(const int *)b; }
void native_sort(int *p, size_t n) { qsort(p, n, sizeof *p, compare); }
