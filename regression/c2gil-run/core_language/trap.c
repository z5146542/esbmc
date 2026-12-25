#include <stdlib.h>

/* A program that reaches a trap or abort() has failed. */
int main(void)
{
  int *p = malloc(4);
  *p = 1;
  if (*p == 2)
    __builtin_trap();
#ifdef TWIN
  if (*p == 1)
    __builtin_trap();
#endif
#ifdef TWIN2
  if (*p == 1)
    abort();
#endif
  return 0;
}
