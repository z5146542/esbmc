#include <assert.h>

/* A local without a first value has none. */
int main(void)
{
  int x;
#ifndef TWIN
  x = 1;
#endif
  int y = x + 1;
  return 0;
}
