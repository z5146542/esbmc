#include <assert.h>
// The padding of a structure holds no value: a byte of it can be copied, and nothing else.
struct pair { char c; int i; };
int main(void)
{
  struct pair x = {1, 2};
  unsigned char *p = (unsigned char *)&x, first = p[0], between = p[1], copy = between;
  assert(first == 1 && x.i == 2);
#ifdef TWIN
  assert(copy == between);
#endif
  return 0;
}
