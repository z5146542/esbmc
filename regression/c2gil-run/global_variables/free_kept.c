#include <assert.h>
#include <cheriintrin.h>
#include <stdlib.h>
// free() answers its argument without the tag, and that goes into the global pointer that was freed.
int *kept;
int main(void)
{
  kept = malloc(sizeof *kept);
  *kept = 1;
  assert(cheri_tag_get(kept));
  free(kept);
#ifdef TWIN
  assert(cheri_tag_get(kept));
#else
  assert(!cheri_tag_get(kept));
#endif
  return 0;
}
