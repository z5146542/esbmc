// Where C fixes the order of a call and a use of what it changes: a comma, && and ||, ? :, a full expression, and each declarator.
#include <assert.h>
int g;
int up(void) { return ++g; }
int twice(int n) { return 2 * n; }
int main(void)
{
  int x, r = (x = g, up(), x * 10 + g);
  assert(r == 1);
  r = g == 1 && up() == 2 && g == 2;
  assert(r);
  r = (g ? g : 9) == 2 ? up() + 10 : g;
  assert(r == 13);
  int a = g, b = up(), c = g;
  assert(a == 3 && b == 4 && c == 4);
  g += up(); // the call comes before or after g's reading and writing as one step, and its value is needed: 5 + 5
  assert(g == 10);
  r = twice((g = 3, up())) + 0 * twice(1);
  assert(r == 8 && g == 4);
  for (int i = g; i < up(); i += 2)
    r = i;
  assert(r == 4 && g == 6);
#ifdef TWIN
  assert(g == 7);
#endif
  return 0;
}
