#include <assert.h>
#include <stddef.h>
#include <stdlib.h>
// Attributes that change nothing a program computes.
struct __attribute__((packed)) tight { char c; int i; };
struct wide { char c; _Alignas(32) char d; };
enum __attribute__((flag_enum, enum_extensibility(open))) flags { ONE = 1, TWO = 2 };
typedef int old __attribute__((deprecated));
static __attribute__((always_inline)) inline int twice(int x) { return x * 2; }
__attribute__((noinline, warn_unused_result, nothrow, deprecated)) int thrice(int x) { return x + x + x; }
int kind(int x, __attribute__((unused)) int y)
{
  switch (x)
  {
  case 1:
    x++;
    __attribute__((fallthrough));
  case 2:
    return x + 10;
  default:
    return 0;
  }
}
int main(void)
{
  _Alignas(64) char wide_block[8] = {1};
  _Alignas(int) int __attribute__((unused)) unused = 3;
  void **q = (void **)wide_block;
  struct tight t;
  t.c = 1;
  struct wide w = {3, 4};
  old o = 5;
  max_align_t m;
  assert(twice(4) == 8 && thrice(3) == 9);
  assert(kind(1, 0) == 12 && kind(2, 0) == 12 && kind(3, 0) == 0);
  assert(sizeof t == 5 && sizeof w == 64 && (char *)&w.d - (char *)&w == 32);
  assert((char *)&t.i - (char *)&t == 1 && t.c == 1 && w.d == 4 && o == 5 && wide_block[0] == 1);
  assert(ONE + TWO == 3 && sizeof m >= 16 && q != 0);
#ifdef TWIN
  assert(kind(1, 0) == 0);
#endif
  return 0;
}
