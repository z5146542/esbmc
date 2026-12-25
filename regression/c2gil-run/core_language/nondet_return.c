#include <assert.h>
int nondet_int();

/* An input that is a function's answer, and is not a missing return. */
int input(void)
{
  return nondet_int();
}

int main(void)
{
  int x = input();
  if (x > 3)
    assert(x - 3 > 0);
#ifdef TWIN
  assert(x != 5);
#endif
  return 0;
}
