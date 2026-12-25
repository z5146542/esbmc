// Members of a local structure, by name, through a pointer, and nested.
#include <assert.h>
#include <stdlib.h>
struct in { char c; short s; };
struct outer { int a; struct in i; int v[3]; long l; _Bool b; };
int main(void)
{
  struct outer x = {1, {'c', 2}, {3, 4}, .l = 5};
  struct outer *p = &x, *q = malloc(2 * sizeof *q);
  assert(x.a == 1 && x.i.c == 'c' && x.i.s == 2 && x.v[1] == 4 && x.v[2] == 0 && x.l == 5 && !x.b);
  p->i.s += 5;
  x.v[p->a + 1] = 9;
  p->b = 7;
  assert(x.i.s == 7 && p->v[2] == 9 && x.b == 1);
  q[1].l = 6;
  (q + 1)->i.c = 'd';
  q++;
  assert(q->l == 6 && q->i.c == 'd' && q - 1 == q - 1);
  int *inside = &p->v[1];
  assert(*inside == 4 && inside[1] == 9);
#ifdef TWIN
  q[1].a = 0;
#endif
  free(--q);
  return 0;
}
