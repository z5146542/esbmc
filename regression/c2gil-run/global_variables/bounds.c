#include <assert.h>
#include <cheriintrin.h>
// A global's capability has the bounds of the variable, a member's or an element's those of the whole, and all the permissions.
struct pair { char c; int i; } pair;
int numbers[6], one;
int main(void)
{
  int *last = &numbers[5];
  assert(cheri_length_get(&one) == sizeof one && cheri_length_get(numbers) == sizeof numbers);
  assert(cheri_length_get(&pair.i) == sizeof pair && cheri_offset_get(&pair.i) == 4 && cheri_offset_get(last) == 20);
  assert(cheri_tag_get(last) && &numbers[2] == numbers + 2 && &one != &numbers[0]);
  *last = 3;
  *(&pair.i) = 4;
  assert(numbers[5] + pair.i == 7);
#ifdef TWIN
  last[1] = 1;
#endif
#ifdef TWIN2
  (&one)[-1] = 1;
#endif
  return 0;
}
