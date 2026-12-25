#include <assert.h>

/* The address of a block's local, used after the way out that WAY says. */
int leave(int way)
{
  int a = 1;
  int *p = &a;
  for (int i = 0; i < 2; i++)
  {
    int b = i + 10;
    if (way == 1)
      p = &b;
    if (i == 0)
      continue;
    if (way == 2)
      p = &b;
    if (i == 1)
      break;
  }
  if (way == 3)
  {
    int c = 3;
    p = &c;
    goto out;
  }
  if (way == 4)
  {
    int d = 4;
    p = &d;
  }
out:
  return *p;
}
#ifndef WAY
#define WAY 0
#endif
int main(void)
{
  assert(leave(WAY) == 1);
  return 0;
}
