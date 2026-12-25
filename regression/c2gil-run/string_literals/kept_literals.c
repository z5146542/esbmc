#include <assert.h>
// Pointers to string literals that are kept in memory.
const char *global = "one", *same = "one";
const char *const table[2] = {"red", "blue"};
struct entry { const char *name; char text[4]; } entry = {"key", "val"};
int main(void)
{
  assert(global[1] == 'n' && table[1][3] == 'e' && entry.name[2] == 'y' && entry.text[2] == 'l' && entry.text[3] == 0);
  global = table[0];
#ifdef TWIN
  assert(global[0] == 'o');
#else
  assert(global[0] == 'r' && same[0] == 'o');
#endif
  return 0;
}
