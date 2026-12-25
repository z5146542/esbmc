#include <assert.h>
#include <cheri/cheric.h>
#include <stdlib.h>

/* The names of the older header. */
int main(void)
{
  char *p = malloc(32);
  assert(cheri_gettag(p) && cheri_getlen(p) == 32);
  char *q = cheri_setbounds(p, 8);
  assert(cheri_getlen(q) == 8 && cheri_getoffset(q) == 0);
  assert(!cheri_gettag(cheri_cleartag(q)));
#ifdef TWIN
  q[8] = 0;
#endif
  return 0;
}
