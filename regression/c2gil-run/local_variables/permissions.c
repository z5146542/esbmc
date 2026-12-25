#include <assert.h>
#include <cheriintrin.h>
#include <stdlib.h>

/* Permissions as a mask, on a local's capability and on malloc's. */
int main(void)
{
  int x = 1;
  int *p = &x;
  int *r = cheri_perms_and(p, CHERI_PERM_LOAD | CHERI_PERM_LOAD_CAP);
  int *w = cheri_perms_clear(p, CHERI_PERM_LOAD);
  assert(cheri_perms_get(r) == (CHERI_PERM_LOAD | CHERI_PERM_LOAD_CAP));
  assert((cheri_perms_get(w) & CHERI_PERM_LOAD) == 0 && (cheri_perms_get(w) & CHERI_PERM_STORE) != 0);
  assert(cheri_perms_get(p) == cheri_perms_get(malloc(1)));
  assert((cheri_perms_get(p) & CHERI_PERM_EXECUTE) == 0);
  assert(cheri_perms_get(cheri_perms_and(p, 0)) == 0 && cheri_tag_get(cheri_perms_and(p, 0)));
  *w = 5;
  assert(*r == 5);
#ifdef TWIN
  *r = 6;
#endif
#ifdef TWIN2
  x = *w;
#endif
  return 0;
}
