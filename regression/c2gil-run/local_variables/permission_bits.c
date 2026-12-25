// The six bits of a mask, with clang's own values for the target, against the runtime's permissions by name.
#include <assert.h>
#include <stdlib.h>

// The runtime's numbers for a permission, in the order of its list.
enum { LOAD, STORE, CAP_LOAD, CAP_STORE, CAP_STORE_LOCAL, GLOBAL, ALL };
int i__builtin_cheri_perms_get(void *cap, int which);

static void check(void *all, int which, unsigned long bit)
{
  void *less = __builtin_cheri_perms_and(all, ~bit);
  void *only = __builtin_cheri_perms_and(all, bit);
  for (int i = 0; i < ALL; i++)
  {
    assert(i__builtin_cheri_perms_get(less, i) == (i != which));
    assert(i__builtin_cheri_perms_get(only, i) == (i == which));
  }
  assert(__builtin_cheri_perms_get(only) == bit);
  assert(__builtin_cheri_perms_get(less) + bit == __builtin_cheri_perms_get(all));
}

int main(void)
{
  void *p = malloc(16);
  check(p, LOAD, __CHERI_CAP_PERMISSION_PERMIT_LOAD__);
  check(p, STORE, __CHERI_CAP_PERMISSION_PERMIT_STORE__);
  check(p, CAP_LOAD, __CHERI_CAP_PERMISSION_PERMIT_LOAD_CAPABILITY__);
  check(p, CAP_STORE, __CHERI_CAP_PERMISSION_PERMIT_STORE_CAPABILITY__);
  check(p, CAP_STORE_LOCAL, __CHERI_CAP_PERMISSION_PERMIT_STORE_LOCAL__);
#ifdef TWIN
  check(p, GLOBAL, __CHERI_CAP_PERMISSION_PERMIT_EXECUTE__);
#endif
  check(p, GLOBAL, __CHERI_CAP_PERMISSION_GLOBAL__);
  return 0;
}
