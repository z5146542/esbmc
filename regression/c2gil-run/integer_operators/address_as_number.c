#include <assert.h>
#include <cheriintrin.h>
#include <stdlib.h>
#include <string.h>

/* The distance of two addresses is a number and can be a size. An address is no
   number that the program can know, and is refused where one is needed. */
int main(void)
{
  char *x = malloc(32), *y = malloc(32);
  if (!x || !y)
    return 0;
  char *z = x + 20;
  unsigned long a = (unsigned long)x, b = (unsigned long)z, c = (unsigned long)y;
  memset(y, 1, b - a);
  assert(y[19] == 1 && x + (b - a) == z && z - (b - a) == x);
  assert(cheri_length_get(cheri_bounds_set(x, b - a)) == 20);
#ifdef WAY
#if WAY == 1
  assert(a + c == c + a);
#elif WAY == 2
  z = x + a;
#elif WAY == 3
  z = x - a;
#elif WAY == 4
  memset(y, 1, b);
#elif WAY == 5
  memcpy(y, x, b);
#elif WAY == 6
  z = malloc(b);
#elif WAY == 7
  z = cheri_bounds_set(x, b);
#endif
#endif
  return 0;
}
