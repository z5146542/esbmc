#include <assert.h>
#include <limits.h>

/* Division truncates, and the remainder has the sign of the left operand. */
int main(void)
{
  int a = 7, b = 2;
  assert(a / b == 3 && a % b == 1);
  assert(-a / b == -3 && -a % b == -1);
  assert(a / -b == -3 && a % -b == 1);
  assert(-a / -b == 3 && -a % -b == -1);
  assert(0 / b == 0 && 0 % b == 0 && 1 / b == 0 && -1 / b == 0);
  long l = LONG_MIN;
  assert(l / 10 == -922337203685477580 && l % 10 == -8);
  assert(l / l == 1 && l % 1 == 0 && INT_MIN / 1 == INT_MIN);
  unsigned u = 4000000000u;
  assert(u / 7 == 571428571 && u % 7 == 3 && u / u == 1);
  unsigned long ul = ULONG_MAX;
  assert(ul / 10 == 1844674407370955161ul && ul % 10 == 5);
  assert(-1 / 2u == 2147483647u && -1 % 2u == 1u);
  signed char c = -128;
  int d = -1;
  assert(c / d == 128);
#ifdef TWIN
  assert(-a / b == -4);
#endif
#ifdef TWIN2
  assert(-a % b == 1);
#endif
  return 0;
}
