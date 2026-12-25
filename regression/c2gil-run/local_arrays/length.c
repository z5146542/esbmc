// The usual way to write the length of an array.
#include <assert.h>
int main(void)
{
  int a[4] = {1, 2, 3, 4};
  int sum = 0;
  for (unsigned i = 0; i < sizeof a / sizeof a[0]; i++)
    sum += a[i];
  assert(sum == 10);
#ifdef TWIN
  return a[sizeof a / sizeof a[0]];
#endif
  return 0;
}
