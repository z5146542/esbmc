#include <assert.h>
#include <cheriintrin.h>
#include <stdlib.h>

int main(void)
{
  char *p = malloc(32);
  assert(cheri_length_get(p) == 32 && cheri_offset_get(p) == 0);
  char *q = cheri_bounds_set(p + 8, 4);
  assert(cheri_tag_get(q));
  assert(cheri_length_get(q) == 4 && cheri_offset_get(q) == 0);
  assert(cheri_address_get(q) == cheri_address_get(p) + 8);
  assert(cheri_base_get(q) == cheri_address_get(q));
  q[3] = 1;
  assert(p[11] == 1);
  char *r = cheri_tag_clear(q);
  assert(!cheri_tag_get(r) && cheri_length_get(r) == 4);
  char *s = cheri_address_set(p, cheri_address_get(q));
  *s = 3;
  assert(*q == 3 && cheri_length_get(s) == 32);
#ifdef TWIN
  q[4] = 1;
#endif
#ifdef TWIN2
  *r = 1;
#endif
  return 0;
}
