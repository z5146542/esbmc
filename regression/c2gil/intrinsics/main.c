#include <cheriintrin.h>
#include <stdlib.h>
int main(void)
{
  char *p = malloc(16);
  char *q = cheri_bounds_set(p, 8);
  return cheri_tag_get(q) && cheri_length_get(q) == 8 && cheri_address_get(q) == cheri_base_get(p);
}
