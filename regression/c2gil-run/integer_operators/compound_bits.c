#include <assert.h>

/* The compound assignments, which compute at C's type and store at the variable's. */
int main(void)
{
  unsigned short us = 50000;
  us /= -100;
  assert(us == 65036);
  us %= 1000;
  assert(us == 36);
  us |= 0x10001;
  assert(us == 37);
  us ^= -1;
  assert(us == 65498);
  us >>= 3l;
  assert(us == 8187);
  signed char c = -100;
  c >>= 1u;
  assert(c == -50);
  c /= 7u;
  assert(c == 29);
  c = -50;
  c /= 7;
  assert(c == -7);
  c ^= 0x55;
  assert(c == -84);
  int i = -9;
  i %= 4l;
  assert(i == -1);
  i /= 2u;
  assert(i == 2147483647);
#ifdef TWIN
  assert(i == 0);
#endif
  return 0;
}
