#include <stdlib.h>

/* A new block has no values. */
int main(void)
{
  int *p = malloc(sizeof(int));
#ifndef TWIN
  *p = 1;
#endif
  int y = *p + 1;
  free(p);
  return 0;
}
