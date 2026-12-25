// A block starts at a multiple of 16, a capability's size, and the model says no more: a mask above 15 on an address is an error,
// also where C promises the answer.
#include <assert.h>
#include <cheriintrin.h>
int main(void)
{
  _Alignas(64) int x = 5;
#ifdef TWIN
  assert((cheri_address_get(&x) & 63) == 0);
#else
  assert((cheri_address_get(&x) & 15) == 0);
#endif
  return x - 5;
}
