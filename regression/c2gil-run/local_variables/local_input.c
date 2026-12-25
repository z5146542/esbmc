#include <assert.h>
int nondet_int();

/* Two locals in memory with any values, exchanged by a function. */
void swap(int *a, int *b)
{
  int t = *a;
  *a = *b;
  *b = t;
}
int main(void)
{
  int x = nondet_int(), y = nondet_int();
  int x0 = x, y0 = y;
  if (x0 < y0)
    swap(&x, &y);
  assert(x >= y);
  assert((x == x0 && y == y0) || (x == y0 && y == x0));
#ifdef TWIN
  assert(x != y);
#endif
  return 0;
}
