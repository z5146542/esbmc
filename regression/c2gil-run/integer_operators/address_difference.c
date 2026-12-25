#include <assert.h>
#include <cheriintrin.h>
#include <stdlib.h>

/* The difference of two addresses has the C type of its operands. */
int main(void)
{
  char *x = malloc(32);
  if (!x)
    return 0;
  char *z = x + 20;
  unsigned long a = (unsigned long)x, b = (unsigned long)z;
  /* 2^64 - 20 and 20 */
  assert(a - b > b - a && a - b == -20ul);
  assert((a - b) >> 63 == 1 && (a - b) / 2 == 0x7ffffffffffffff6ul);
  assert(cheri_address_get(z) - cheri_base_get(z) == 20);
  unsigned long c = b;
  c -= a;
  assert(c == 20 && c / 8 == 2);
  /* -20 and 20 */
  long s = (long)a, t = (long)b;
  assert(s - t < t - s && s - t == -20 && (s - t) / 8 == -2 && (s - t) >> 4 == -2);
#ifdef TWIN
  assert(a - b < b - a);
#endif
#ifdef TWIN2
  assert((a - b) >> 63 == 0);
#endif
#ifdef WAY
#if WAY == 1
  assert((a - b) / 2 == -10ul);
#elif WAY == 2
  assert(cheri_address_get(z) - cheri_base_get(z) != 20);
#elif WAY == 3
  assert(s - t > t - s);
#endif
#endif
  return 0;
}
