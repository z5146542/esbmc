#include <assert.h>

int kind(int x)
{
  int r = 0;
  switch (x)
  {
  case 1:
    r = 10;
    break;
  case 2:
    r = 20;
  case 3:
    r = r + 3;
    break;
  default:
    r = -1;
  }
  return r;
}

int sign(int x)
{
  if (x > 0)
    return 1;
  else if (x < 0)
    return -1;
  return 0;
}

int main(void)
{
  assert(kind(1) == 10);
  assert(kind(2) == 23);
  assert(kind(3) == 3);
  assert(kind(7) == -1);
  assert(sign(5) == 1 && sign(-5) == -1);
#ifdef TWIN
  assert(sign(0) == 1);
#else
  assert(sign(0) == 0);
#endif
  return 0;
}
