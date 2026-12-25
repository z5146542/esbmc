// An array whose size comes from the input.
#include <assert.h>
int nondet_int(void);
int main(void)
{
  int n = nondet_int();
#ifndef TWIN2
  if (n < 1 || n > 1000)
    return 0;
#endif
  int v[n];
  v[0] = 1;
  v[n - 1] = 2;
  assert(v[0] == (n == 1 ? 2 : 1));
#ifdef TWIN
  v[n] = 3;
#endif
  return 0;
}
