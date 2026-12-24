#include <stdlib.h>
int main(void)
{
  int *p = malloc(4);
  if (!p)
    abort();
  __builtin_trap();
  return 0;
}
