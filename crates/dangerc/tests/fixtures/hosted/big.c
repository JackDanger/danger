// C host of big.dg: the effect answers 0, as `spec Big` allows.
#include <stdint.h>
int32_t big_danger_start(void);
uint64_t big_put(uint64_t v) { (void) v; return 0; }
int main(void) { return big_danger_start() == 0 ? 0 : 1; }
