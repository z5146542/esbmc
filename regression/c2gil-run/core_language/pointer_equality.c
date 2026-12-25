#include <assert.h>
#include <cheriintrin.h>
#include <stdlib.h>

/* Pointers are equal if their addresses are. */
int main(void)
{
  int *p = malloc(4), *q = malloc(4);
  assert(p != q && !(p == q));
  assert(p != NULL && NULL != q);
  assert(p == cheri_tag_clear(p));
#ifdef TWIN
  assert(p < q || q < p);
#endif
  return 0;
}
