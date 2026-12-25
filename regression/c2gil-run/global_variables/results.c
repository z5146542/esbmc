#include <assert.h>
// The result of a call is stored after the call, in a variable that the call changes itself.
#include <stdlib.h>
int n = 1;
int twice(int k) { n = 100; return 2 * k; }
int main(void)
{
  n = twice(n);
  assert(n == 2);
  n += twice(3);
#ifdef TWIN
  assert(n == 2);
#else
  assert(n == 8 || n == 106); // C leaves open whether n is read before the call
#endif
  int *p = malloc(sizeof *p);
  *p = n;
  n = *p;
  free(p);
  return 0;
}
