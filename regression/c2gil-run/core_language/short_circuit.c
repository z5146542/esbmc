#include <assert.h>
#include <stdlib.h>

/* The second operand loads through the pointer that the first one tests. */
int main(void)
{
  int *none = NULL;
  int *one = malloc(sizeof(int));
  *one = 1;
#ifdef TWIN
  int a = *none && none;
#else
  int a = none && *none;
#endif
  int b = one && *one;
  int c = !none || *none;
  int d = (none && *none) || (one && *one == 1);
  assert(a == 0 && b == 1 && c == 1 && d == 1);
  if (none && *none == 0)
    assert(0);
  int e = none ? *none : 5;
  int f = one ? *one : 5;
  assert(e == 5 && f == 1);
  free(one);
  return 0;
}
