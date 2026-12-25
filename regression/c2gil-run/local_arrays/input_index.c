// An index that comes from the input, tested and not tested.
#include <assert.h>
int nondet_int(void);
int main(void)
{
  int a[3] = {10, 20, 30};
  int i = nondet_int();
#ifndef TWIN
  if (i < 0 || i > 2)
    return 0;
#endif
  int x = a[i];
  assert(x >= 10 && x <= 30);
  return 0;
}
