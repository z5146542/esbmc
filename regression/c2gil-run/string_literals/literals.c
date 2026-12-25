#include <assert.h>
#include <string.h>
// String literals: as a pointer, indexed, in an initial value, a wide one, __func__, and as an argument.
const char *global = "one", *same = "one";
const char *const table[2] = {"red", "blue"};
struct entry { const char *name; char text[4]; } entry = {"key", "val"};
int length(const char *s) { int n = 0; while (s[n]) n++; return n; }
int main(void)
{
  const char *local = "a\"b\\c";
  const int *wide = (const int *)L"xy";
  char copy[] = "one";
  assert(length(local) == 5 && local[1] == '"' && local[3] == '\\' && sizeof "abc" == 4 && "abc"[2] == 'c');
  assert(wide[1] == 'y' && wide[2] == 0 && length(__func__) == 4 && length("") == 0 && "a\0b"[2] == 'b');
  assert(!strcmp(copy, "one") && strlen("four") == 4);
  copy[0] = 'O';
  assert(!strcmp(copy, "One"));
#ifdef TWIN
  assert(length("abc") == 4);
#endif
#ifdef TWIN2
  assert("abc"[4] == 0);
#endif
  return 0;
}
