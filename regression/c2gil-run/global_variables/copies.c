#include <assert.h>
// A global structure is copied by an assignment, as an argument and as a result.
struct pair { char c; int i; } given = {1, 2}, other;
struct pair changed(struct pair p) { p.i++; given.c = 5; return p; }
int main(void)
{
  other = given;
  given = changed(other);
  assert(given.c == 1 && given.i == 3 && other.i == 2);
#ifdef TWIN
  assert(other.i == 3);
#endif
  return 0;
}
