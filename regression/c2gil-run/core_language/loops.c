#include <assert.h>

int main(void)
{
  int sum = 0;
  for (int i = 0; i < 10; i++)
  {
    if (i == 3)
      continue;
    if (i == 6)
      break;
    sum += i;
  }
  assert(sum == 12);

  int n = 0;
  while (n < 4)
    n++;
  do
    n++;
  while (n < 3);
  assert(n == 5);

  int pairs = 0;
  for (int i = 0; i < 3; i++)
    for (int j = i; j < 3; j++)
    {
      int fresh = 0;
      fresh++;
      pairs += fresh;
    }
  assert(pairs == 6);

  int k = 0;
again:
  k++;
  if (k < 3)
    goto again;
#ifdef TWIN
  assert(k == 4);
#else
  assert(k == 3);
#endif
  return 0;
}
