// A capability copied byte by byte: the copy has the address and no tag.
#include <assert.h>
#include <cheriintrin.h>
int main(void)
{
  int x = 5;
  int *p = &x, *q;
  unsigned char *from = (unsigned char *)&p, *to = (unsigned char *)&q;
  for (unsigned i = 0; i < sizeof p; i++)
    to[i] = from[i];
  assert(q == p);
#ifdef TWIN
  assert(cheri_tag_get(q));
#else
  assert(!cheri_tag_get(q));
#endif
  return 0;
}
