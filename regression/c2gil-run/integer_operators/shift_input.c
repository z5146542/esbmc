#include <assert.h>
int nondet_int();
unsigned nondet_uint();

/* A shift to the right divides by a power of 2, rounding down; ~ is exact for each value. */
int main(void)
{
  int a = nondet_int();
  unsigned u = nondet_uint();
  int s = a >> 3;
  assert(s * 8l <= a && a < s * 8l + 8);
  assert(u >> 3 == u / 8);
  assert(~a == -1 - a && ~~a == a && ~a != a);
  assert(~u == 4294967295u - u && ~~u == u);
#ifdef TWIN
  assert(a >> 3 == a / 8);
#endif
  return 0;
}
