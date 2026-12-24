#include <assert.h>
int main(void)
{
  int x = 1;
  if (x == 1)
    x = 2;
  else
    x = 3;
  if (x == 2)
    x = 4;
  assert(x == 4);
  return 0;
}
