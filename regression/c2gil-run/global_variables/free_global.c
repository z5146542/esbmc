#include <stdlib.h>
// A global is not from malloc().
int n;
int main(void)
{
  free(&n);
  return 0;
}
