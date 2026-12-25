#include <stdlib.h>

/* A local's block is not free()'s to free. The twin frees a block of malloc(). */
int main(void)
{
  int x = 1;
  int *p = &x;
#ifdef TWIN
  p = malloc(4);
#endif
  free(p);
  return 0;
}
