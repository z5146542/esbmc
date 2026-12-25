#include <assert.h>
#include <limits.h>

/* |, ^, ~ and shifts to the right, signed and not, at three widths. */
int main(void)
{
  int a = 12, b = 10;
  assert((a | b) == 14 && (a ^ b) == 6 && (a & ~b) == 4 && ~a == -13);
  assert((-1 | b) == -1 && (-1 ^ b) == -11 && ~INT_MAX == INT_MIN);
  assert(a >> 2 == 3 && a >> 4 == 0 && -a >> 2 == -3 && -1 >> 31 == -1 && -7 >> 1 == -4);
  unsigned u = 0xf0f0f0f0u;
  assert((u | 0xf) == 0xf0f0f0ffu && (u ^ UINT_MAX) == ~u && ~u == 0x0f0f0f0fu && u >> 28 == 15);
  long l = LONG_MIN;
  assert(l >> 63 == -1 && (l ^ -1l) == LONG_MAX && (l | 1) == -LONG_MAX && ~l == LONG_MAX);
  unsigned long ul = 1ul << 63;
  assert(ul >> 63 == 1 && (ul | 1) == 9223372036854775809ul && ~0ul == ULONG_MAX);
  unsigned char c = 200;
  assert(~c == -201 && (unsigned char)~c == 55 && c >> 3 == 25);
#ifdef TWIN
  assert(-7 >> 1 == -3);
#endif
#ifdef TWIN2
  assert(~u == -u);
#endif
  return 0;
}
