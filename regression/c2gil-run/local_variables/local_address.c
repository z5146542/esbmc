#include <assert.h>
#include <cheriintrin.h>

/* A local, a parameter, and one of each type, read and written through their addresses. */
void add(int *p, int n) { *p += n; }
int parameter(int x, int *old)
{
  *old = x;
  add(&x, 5);
  return x;
}
int main(void)
{
  int x = 1, y;
  add(&x, 2);
  assert(x == 3);
  int r = parameter(x, &y);
  assert(r == 8 && x == 3 && y == 3);
  unsigned char c = 255;
  unsigned char *pc = &c;
  (*pc)++;
  assert(c == 0);
  _Bool b = 0;
  *&b = 7;
  assert(b == 1);
  long l = -1;
  long *pl = &l;
  assert(*pl == -1);
  *pl <<= 40;
  assert(l == -1099511627776);
  assert(cheri_length_get(&x) == 4 && cheri_length_get(pl) == 8 && cheri_offset_get(&c) == 0);
  assert(cheri_tag_get(&x) && &x != &y && pl == &l);
#ifdef TWIN
  assert(x == 8);
#endif
#ifdef TWIN2
  int *q = &x;
  q[1] = 0;
#endif
  return 0;
}
