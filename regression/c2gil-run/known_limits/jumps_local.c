#include <assert.h>

/* A jump back over a declaration that loses nothing: no pointer to d is kept. It is refused all the same, since d is in memory.
   The twin takes no address of d, which is then no block, and is translated. */
void set(int *p, int v) { *p = v; }
int main(void)
{
  int turns = 0, seen = 0;
  {
  again:;
    int d;
#ifdef TWIN
    d = turns;
#else
    set(&d, turns);
#endif
    seen += d;
    if (++turns < 4)
      goto again;
  }
  assert(seen == 6);
  return 0;
}
