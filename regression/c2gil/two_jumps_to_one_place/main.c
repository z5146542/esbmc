#include <assert.h>
int main(void)
{
  int x = 1;
  if (x != 1)
    goto out;
  assert(x == 1);
  if (x != 2)
    goto out;
  assert(x == 2);
out:
  return 0;
}
