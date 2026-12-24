#include <stdlib.h>
int main(void)
{
  long **pp = malloc(sizeof(long *));
  *pp = malloc(2 * sizeof(long));
  (*pp)[1] = 7;
  char *c = (char *)*pp;
  c[1] = 0;
  return 0;
}
