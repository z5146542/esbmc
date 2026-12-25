// More alignment for a variable and a member: the values and the layout are C's.
#include <assert.h>
#include <stddef.h>
struct line { char c; _Alignas(32) int n; };
int main(void)
{
  _Alignas(64) int x = 5;
  _Alignas(32) char a[3] = {1, 2, 3};
  int y __attribute__((aligned(16))) = 7;
  struct line l = {1, 2}, *p = &l;
  int *q = &x;
  *q += y + a[2];
  p->n += *q;
  assert(x == 15 && l.n == 17 && l.c == 1);
  assert((char *)&p->n - (char *)p == offsetof(struct line, n));
  assert(sizeof l == 64);
#ifdef TWIN
  assert(x == 5);
#endif
  return 0;
}
