#include <stdlib.h>

/* The pointer is freed from where it is kept in memory. Its tag stays, so the
   second call meets the freed block. */
int main(void)
{
  int **pp = malloc(sizeof(int *));
  *pp = malloc(4);
  free(*pp);
#ifndef TWIN
  free(*pp);
#endif
  free(pp);
  return 0;
}
