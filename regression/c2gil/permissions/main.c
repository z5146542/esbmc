#include <cheriintrin.h>
int main(void)
{
  int x = 1;
  int *p = cheri_perms_and(&x, CHERI_PERM_LOAD);
  return cheri_perms_get(p) & CHERI_PERM_STORE;
}
