// A capability made from an array has the bounds of the whole array.
#include <assert.h>
int main(void)
{
  int a[4] = {0};
  int *p = &a[1];
  assert(__builtin_cheri_length_get(p) == 16);
  assert(__builtin_cheri_offset_get(p) == 4);
  assert(__builtin_cheri_base_get(p) == __builtin_cheri_base_get(a));
  int *q = __builtin_cheri_bounds_set(p, 8);
  q[1] = 1;
#ifdef TWIN
  q[2] = 1;
#endif
  return a[2] - 1;
}
