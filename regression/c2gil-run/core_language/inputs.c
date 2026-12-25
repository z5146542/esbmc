#include <assert.h>
#include <stdlib.h>
int nondet_int(void);
#include <stdbool.h>
#include <stdint.h>

unsigned nondet_uint(void);
unsigned char nondet_uchar(void);
short nondet_short(void);
long nondet_long(void);
_Bool nondet_bool(void);

/* Each input has its type's range, and is new each time. */
int main(void)
{
  assert(nondet_uint() >= 0);
  assert(nondet_uchar() <= 255);
  short s = nondet_short();
  assert(-32768 <= s && s <= 32767);
  long l = nondet_long();
  assert(l <= INT64_MAX);
  bool b = nondet_bool();
  assert(b == 0 || b == 1);

  int sum = 0;
  for (int i = 0; i < 2; i++)
  {
    int x = nondet_int();
    __ESBMC_assume(x == i);
    sum += x;
  }
  assert(sum == 1);
#ifdef TWIN
  assert(nondet_uchar() < 255);
#endif
#ifdef TWIN2
  assert(nondet_int() == nondet_int());
#endif
  return 0;
}
