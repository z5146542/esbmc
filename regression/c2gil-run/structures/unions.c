// The members of a union share their bytes; an integer's lowest byte comes first.
#include <assert.h>
union u { int i; unsigned char b[4]; struct { short low, high; } half; };
static int third(union u x)
{
  x.b[0] = 0;
  return x.b[2];
}
int main(void)
{
  union u x = {0x01020304}, y = {.half = {5, 6}};
  assert(x.b[0] == 4 && x.b[3] == 1 && x.half.high == 0x0102);
  x.b[1] = 0xff;
  assert(x.i == 0x0102ff04 && third(x) == 2 && x.b[0] == 4);
  assert(y.i == 0x60005 && sizeof x == 4);
  y = x;
  assert(y.half.low == (short)0xff04);
#ifdef TWIN
  y.b[3] = 9;
  assert(y.i == x.i);
#endif
  return 0;
}
