#include <assert.h>
#include <stdlib.h>

struct pool;
int release(int free, int exit)
{
  return free - exit;
}

/* The names that the prelude replaces, as names of the program's own. */
int main(void)
{
  int malloc = 3;
  assert(release(malloc, 1) == 2);
  {
    int realloc = 4;
    malloc += realloc;
  }
#ifdef TWIN
  assert(malloc == 3);
#else
  assert(malloc == 7);
#endif
  return 0;
}
