#include <assert.h>

/* Each call has its own local. */
int depth(int n, int *outer)
{
  int mine = n;
  if (n == 0)
    return *outer;
  int r = depth(n - 1, &mine);
  assert(mine == n);
#ifdef TWIN
  assert(*outer == mine);
#endif
  return r;
}
int main(void)
{
  int x = 9;
  assert(depth(4, &x) == 1);
  assert(depth(0, &x) == 9);
  return 0;
}
