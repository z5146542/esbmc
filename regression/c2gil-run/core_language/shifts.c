#include <assert.h>
#include <cheriintrin.h>
#include <stdlib.h>

/* Shifts to the left, and the low bits of numbers and of addresses. */
int main(void)
{
  unsigned char c = 200;
  assert(c << 1 == 400);
  c <<= 1;
  assert(c == 144);
  assert(1ul << 40 == 1099511627776ul && (3u << 31) == 2147483648u);
  assert((-1 & 6) == 6 && (13 & 6) == 4);
  char *p = malloc(32);
  assert((cheri_address_get(p) & 15) == 0);
  assert((cheri_address_get(p + 21) & 15) == 5 && (cheri_address_get(p + 21) & 3) == 1);
  int amount = 32;
#ifdef TWIN
  int x = 1 << amount;
#endif
#ifdef TWIN2
  unsigned long y = cheri_address_get(p) & 31;
#endif
  return 0;
}
