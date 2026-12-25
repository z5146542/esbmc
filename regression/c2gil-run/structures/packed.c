#include <assert.h>
// A member of a packed structure at an odd offset. A plain access may be misaligned.
struct __attribute__((packed)) tight { char c; int i; short s; };
int main(void)
{
  struct tight t = {1, 2, 3}, u = t;
  int *p = &u.i;
  *p += 5;
  assert(t.i == 2 && u.i == 7 && u.c == 1 && u.s == 3);
#ifdef TWIN
  assert(t.i == 7);
#endif
  return 0;
}
