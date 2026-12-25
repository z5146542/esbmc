// An array whose size is known at run time, new at each turn of a loop.
#include <assert.h>
int main(void)
{
  int total = 0;
  for (int n = 1; n <= 3; n++)
  {
    int v[n];
    for (int i = 0; i < n; i++)
      v[i] = i + 1;
    assert(sizeof v == 4 * n);
    total += v[n - 1];
#ifdef TWIN
    total += v[n];
#endif
  }
  assert(total == 6);
  return 0;
}
