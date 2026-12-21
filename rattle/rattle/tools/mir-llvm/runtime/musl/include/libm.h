#include <float.h>
#include <math.h>
#include <stdint.h>

#define FORCE_EVAL(x) do { volatile __typeof__(x) forced = (x); (void)forced; } while (0)
