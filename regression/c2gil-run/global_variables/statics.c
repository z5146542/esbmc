#include <assert.h>
// A static variable of a function keeps its value between calls, also between calls of main, and two of one name are two.
static int count(void) { static int calls = 2; return ++calls; }
static int other(void) { static int calls; { static int calls = 50; calls++; } return ++calls; }
static int depth;
int main(void)
{
  static int seen = 10;
  seen++;
  if (depth++ < 2)
    return main();
  assert(seen == 13 && depth == 3);
  count();
  int first = other();
  assert(first == 1 && other() == 2);
#ifdef TWIN
  assert(count() == 3);
#else
  assert(count() == 4);
#endif
  return 0;
}
