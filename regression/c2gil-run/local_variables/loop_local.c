#include <assert.h>
#include <stdlib.h>

/* Each turn of a loop has a new local. All blocks are freed where they should be: none is freed twice. */
void sum(int *to, int *from) { *to += *from; }
int f(int n)
{
  int total = 0;
  while (n > 0)
  {
    int k = n;
    if (k == 7)
    {
      int seven = 7;
      sum(&total, &seven);
      return total;
    }
    n--;
    if (k & 1)
      continue;
    sum(&total, &k);
  }
  return total;
}
int main(void)
{
  assert(f(6) == 12);
  assert(f(7) == 7);
  assert(f(9) == 15);
#ifdef TWIN
  assert(f(9) == 16);
#endif
  return 0;
}
