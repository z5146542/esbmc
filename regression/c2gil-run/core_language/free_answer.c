#include <assert.h>
#include <cheriintrin.h>
#include <stdlib.h>

/* The variable that is freed loses its tag; a copy of it does not. */
int main(void)
{
  int *p = malloc(sizeof(int));
  int *q = p;
  assert(cheri_tag_get(p));
  free((void *)p);
#ifdef TWIN
  assert(cheri_tag_get(p));
#else
  assert(!cheri_tag_get(p));
#endif
  assert(cheri_tag_get(q));
  free(NULL);
  return 0;
}
