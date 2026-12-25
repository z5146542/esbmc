// A capability to a member has the bounds of the whole object, as clang gives it by default.
#include <assert.h>
#include <stddef.h>
struct s { int v[2]; int next; };
int main(void)
{
  struct s x = {{1, 2}, 3};
  int *p = x.v;
  assert(__builtin_cheri_length_get(p) == sizeof x);
  assert(__builtin_cheri_offset_get(&x.next) == offsetof(struct s, next));
  assert(p[2] == 3);
#ifdef TWIN
  p[3] = 0;
#endif
  int *q = __builtin_cheri_bounds_set(p, sizeof x.v);
#ifdef TWIN2
  q[2] = 0;
#endif
  q[1] = 0;
  return x.v[1];
}
