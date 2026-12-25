#include <limits.h>

/* The quotient is one more than the greatest int; the twin's is a long's. */
int main(void)
{
  int b = -1;
#ifdef TWIN
  long a = INT_MIN;
  return a / b != 2147483648;
#elif defined TWIN2
  long a = LONG_MIN;
  return a % b;
#else
  int a = INT_MIN;
  return a / b;
#endif
}
