#include <assert.h>
// The padding of a static object is zero, where that of a local one has no value (C17 6.7.9p10).
struct pair { char c; int i; } zero, given = {1, 2};
int main(void)
{
  unsigned char *p = (unsigned char *)&zero, *q = (unsigned char *)&given;
  assert(p[1] == 0 && q[2] == 0 && q[0] == 1);
#ifdef TWIN
  struct pair local = {1, 2};
  assert(((unsigned char *)&local)[1] == 0);
#endif
  return 0;
}
