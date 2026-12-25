#include <assert.h>

/* Jumps into a block, back over a block that has ended, and into a switch: C starts the local's life at each. */
void set(int *p, int v) { *p = v; }
int main(void)
{
  int turns = 0, seen = 0;
  goto inside;
  {
    int skipped = 4;
  inside:
    set(&skipped, 6);
    seen += skipped;
  }
  {
  again:;
    {
      int d;
      set(&d, turns);
      seen += d;
    }
    if (++turns < 4)
      goto again;
  }
  switch (turns)
  {
    int e;
  case 1:
    set(&e, 100);
    break;
  case 4:
    set(&e, 1000);
    seen += e;
  }
  assert(seen == 1012);
#ifdef TWIN
  assert(turns == 5);
#endif
  return 0;
}
