#include <stdlib.h>

/* The same through a second variable. */
int main(void)
{
  int *p = malloc(4);
  int *q = p;
  free(p);
#ifndef TWIN
  free(q);
#endif
  return 0;
}
