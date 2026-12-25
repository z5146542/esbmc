#include <assert.h>
#include <cheriintrin.h>
#include <stdlib.h>

/* An address plus or minus an integer is an address modulo 2^64. */
int main(void)
{
  char *x = malloc(32);
  if (!x)
    return 0;
  char *z = x + 20;
  unsigned long a = (unsigned long)x, b = (unsigned long)z;
  assert(b + (unsigned long)-8 == b - 8 && b - (unsigned long)-8 == b + 8);
  assert(b + (unsigned long)-8 < b && b - (unsigned long)-8 > b);
  assert(cheri_address_set(z, b + (unsigned long)-8) == x + 12);
  unsigned long c = b;
  c += (unsigned long)-20;
  assert(c == a);
#ifdef TWIN
  assert(b + (unsigned long)-8 != b - 8);
#endif
#ifdef TWIN2
  assert(b + (unsigned long)-8 > b);
#endif
  return 0;
}
