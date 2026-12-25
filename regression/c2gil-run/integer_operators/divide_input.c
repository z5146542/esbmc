#include <assert.h>
int nondet_int();

/* What defines quotient and remainder, for every int but one and every divisor of six. */
int main(void)
{
  int a = nondet_int(), b = nondet_int();
  __ESBMC_assume(a > -2147483647 - 1);
  __ESBMC_assume((b >= -3 && b <= -1) || (b >= 1 && b <= 3));
  int q = a / b, r = a % b;
  assert((long)q * b + r == a);
  assert(r == 0 || (r < 0) == (a < 0));
  assert(-3 < r && r < 3);
#ifdef TWIN
  assert(r >= 0);
#endif
  return 0;
}
