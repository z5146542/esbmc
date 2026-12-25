#include <assert.h>
// A store to a string literal has no meaning in C, and fails for want of the permission; one to an array made from it is fine.
int main(void)
{
  char *s = "ab", copy[] = "ab";
  copy[0] = 'x';
  assert(copy[0] == 'x' && s[0] == 'a');
#ifdef TWIN
  s[0] = 'x';
#endif
  return 0;
}
