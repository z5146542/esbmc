#include <assert.h>
#include <cheriintrin.h>
#include <stddef.h>

/* The address of a pointer computed from NULL is a number. */
int main(void)
{
  char *n = NULL;
  assert(cheri_address_get(n) == 0 && cheri_base_get(n) == 0);
  assert(cheri_address_get(n + 1) == 1 && cheri_address_get(n - 1) == -1ul);
  assert(cheri_address_get(n - 1) > cheri_address_get(n + 1));
  assert(cheri_address_get(n + 8) / 4 == 2 && cheri_address_get(n - 1) >> 63 == 1);
  assert(cheri_address_get(n + 8) == (unsigned long)(n + 8));
#ifdef TWIN
  assert(cheri_address_get(n - 1) < cheri_address_get(n + 1));
#endif
#ifdef TWIN2
  assert(cheri_address_get(n) != 0);
#endif
  return 0;
}
