#include <assert.h>
// Each turn of a loop leaves the block, so each has its own x in C too, and q dangles in the second.
int main(void)
{
  int *q = 0;
  for (int i = 0; i < 2; i++)
  {
    int x = i;
    int *p = &x;
#ifdef TWIN
    if (i) return *q;
#endif
    *p += 1;
    assert(x == i + 1);
    q = p;
  }
  return 0;
}
