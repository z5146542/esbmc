#include <assert.h>
#include <stdlib.h>
#include <string.h>

int main(void)
{
  int *a = calloc(4, sizeof(int));
  assert(a[0] == 0 && a[3] == 0);
  a[1] = 5;
  int *b = malloc(4 * sizeof(int));
  memcpy(b, a, 4 * sizeof(int));
  assert(b[1] == 5);
  memmove(b, b + 1, 3 * sizeof(int));
  assert(b[0] == 5);
  a = realloc(a, 8 * sizeof(int));
  a[7] = 1;
  assert(a[1] == 5 && a[7] == 1);
#ifdef TWIN
  assert(a[6] == 0);
#endif
  free(a);
  free(b);
  return 0;
}
