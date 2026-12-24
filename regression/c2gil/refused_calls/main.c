#include <stdio.h>
int sum(int n, ...)
{
  return n;
}
int unknown(int);
int twice(int x)
{
  return 2 * x;
}
int main(void)
{
  int (*f)(int) = twice;
  f(1);
  sum(1, 2);
  unknown(3);
  printf("%d", 4);
  return 0;
}
