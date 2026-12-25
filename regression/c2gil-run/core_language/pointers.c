#include <assert.h>
#include <stdint.h>
#include <stdlib.h>

int main(void)
{
  int *p = malloc(4 * sizeof(int));
  for (int i = 0; i < 4; i++)
    p[i] = i * i;
  assert(*(p + 2) == 4 && *(1 + p) == 1 && 3 [p] == 9);

  int *q = p;
  assert(*q++ == 0 && *q == 1);
  q += 2;
  assert(q - p == 3 && q > p && p != q);
  q -= 3;
  assert(q == p);
  assert(&p[3] - &p[1] == 2);
  assert(*&p[3] == 9 && &*p == p);
  int64_t back = -1;
  assert((p + 2)[back] == 1);

  /* The step is the size of the type that the pointer has here. */
  unsigned char *bytes = (unsigned char *)p;
  assert(bytes[4] == 1 && bytes[5] == 0 && bytes[12] == 9);
  short *halves = (short *)p;
  assert(halves[2] == 1 && halves[6] == 9);
  assert(((int *)(bytes + 4))[1] == 4);
#ifdef TWIN
  assert(((int *)(bytes + 4))[1] == 1);
#endif
  free(p);
  return 0;
}
