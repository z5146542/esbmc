#include <assert.h>
#include <stdlib.h>

/* Where an object starts is not known. So two addresses are ordered inside one
   object, one past its end included, as unsigned numbers, and nowhere else. Two
   are equal or not in one object, and one inside an object is not 0. */
int main(void)
{
  int *x = malloc(32);
  if (!x)
    return 0;
  unsigned long a = (unsigned long)x, end = (unsigned long)(x + 8), i;
  assert(a < end && a <= a && end > a + 28 && end >= a + 32);
  assert(a != 0 && end != 0 && end - 32 == a && a - 4 != a);
  int n = 0;
  for (i = a; i < end; i += sizeof(int))
    n++;
  assert(n == 8 && i == end);
  for (i = end; i > a; i -= sizeof(int))
    n--;
  assert(n == 0 && i == a);
#ifdef TWIN
  assert(end < a);
#endif
#ifdef TWIN2
  assert(i != a);
#endif
#ifdef WAY
#if WAY == 1
  assert(a - 4 < a);
#elif WAY == 2
  assert(a + (3ul << 61) > a);
#elif WAY == 3
  /* The last i is below the object. */
  for (i = end - sizeof(int); i >= a; i -= sizeof(int))
    n++;
#elif WAY == 4
  assert((long)a < (long)end);
#elif WAY == 5
  assert(a - 4 != 0);
#else
  int *y = malloc(32);
  if (!y)
    return 0;
  unsigned long b = (unsigned long)y;
#if WAY == 6
  assert(a < b || b < a);
#elif WAY == 7
  assert(a != b);
#elif WAY == 8
  /* The new object can be where the old one was. */
  free(x);
  y = malloc(32);
  assert((unsigned long)y != a);
#endif
#endif
#endif
  return 0;
}
