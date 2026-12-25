#include <assert.h>
#include <stdlib.h>

int factorial(int n)
{
  if (n <= 1)
    return 1;
  return n * factorial(n - 1);
}

int even(unsigned n);
int odd(unsigned n)
{
  return n == 0 ? 0 : even(n - 1);
}
int even(unsigned n)
{
  return n == 0 ? 1 : odd(n - 1);
}

void put(int *p, int v)
{
  if (v < 0)
    return;
  *p = v;
  v = 0;
}

long widen(char c)
{
  return c;
}

int *make(int v)
{
  int *p = malloc(sizeof(int));
  *p = v;
  return p;
}

int main(void)
{
  assert(factorial(5) == 120);
  assert(even(6) && odd(3) && !even(5));
  int *p = make(3);
  int v = 9;
  put(p, v);
  assert(*p == 9 && v == 9);
  put(p, -1);
  assert(*p == 9);
  assert(widen(300) == 44);
  make(1);
  *make(2) = 5;
  free(p);
#ifdef TWIN
  assert(factorial(factorial(3)) == 721);
#else
  assert(factorial(factorial(3)) == 720);
#endif
  return 0;
}
