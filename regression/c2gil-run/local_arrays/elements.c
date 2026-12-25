// Elements of local arrays, read and written through every way C has.
#include <assert.h>
int main(void)
{
  int a[4] = {1, 2};
  int *p = a, *q = &a[2];
  assert(a[0] == 1 && a[1] == 2 && a[2] == 0 && a[3] == 0);
  a[2] = 5;
  *(a + 3) = 6;
  2 [a] += 1;
  p[1]++;
  assert(*q == 6 && q[1] == 6 && q[-1] == 3 && a[0] == 1);
  assert(q - p == 2 && q > p && p == a && &a[4] - a == 4);
  assert(sizeof a == 16);
#ifdef TWIN
  assert(a[2] == 5);
#endif
  return 0;
}
