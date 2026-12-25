#include <assert.h>
#include <stdint.h>

int main(void)
{
  int a = 7, b = -3;
  assert(a + b == 4 && a - b == 10 && a * b == -21);
  a += 5;
  a -= 2;
  a *= 3;
  assert(a == 30);
  assert(a++ == 30 && a == 31 && --a == 30);
  assert(-a == -30 && - -a == a);

  unsigned u = 0;
  u--;
  assert(u == 4294967295u);
  uint8_t c = 250;
  c += 10;
  assert(c == 4);
  int8_t s = (int8_t)200;
  assert(s == -56);
  int64_t l = 3000000000;
  assert((int32_t)l == -1294967296);
  assert((uint64_t)-1 == 18446744073709551615ul);
  assert(-1 > 0u);
  assert(sizeof(long) == 8 && sizeof(int *) == 16);
#ifdef TWIN
  assert(-1 < 0u);
#endif
  return 0;
}
