#include <assert.h>
// A constant is read like any other variable. A store to one through a cast fails for want of the permission.
typedef const int fixed;
fixed one = 1;
const int numbers[2] = {2, 3};
const struct pair { int a, b; } pair = {4, 5};
struct mixed { const int a; int b; } mixed = {6, 7};
const volatile int watched = 8;
int main(void)
{
  static const char inside[] = "ab";
  const int *p = numbers;
  assert(one + p[1] + pair.b + mixed.a + watched == 23 && inside[1] == 'b' && sizeof inside == 3);
  mixed.b = 9; // a structure with a constant member is not a constant
  assert(mixed.b == 9);
#ifdef TWIN
  *(int *)&numbers[1] = 1;
#endif
#ifdef TWIN2
  *(int *)&pair.b = 1; // the front end forgets that a structure is constant
#endif
  return 0;
}
