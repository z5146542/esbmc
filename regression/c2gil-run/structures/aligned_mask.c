// The model does not give an alignment above 16, and cannot be seen as if it did: a mask above 15 on an address is an error.
#include <assert.h>
#include <stddef.h>
int main(void)
{
  int x __attribute__((aligned(64))) = 5;
  assert(((size_t)&x & 63) == 0);
  return 0;
}
