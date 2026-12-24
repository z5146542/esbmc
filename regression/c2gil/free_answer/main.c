#include <stdlib.h>
int main(void)
{
  int *p = malloc(4);
  free((void *)p);
  return 0;
}
