// A structure is assigned, chosen, and kept in an array as a value.
#include <assert.h>
struct pair { int a; long b[2]; };
int main(void)
{
  struct pair x = {1, {2, 3}}, y, *p = &y;
  struct pair all[2] = {x, {4}};
  y = x;
  x.b[1] = 9;
  assert(y.a == 1 && y.b[0] == 2 && y.b[1] == 3);
  *p = all[1];
  assert(y.a == 4 && y.b[1] == 0 && all[0].b[1] == 3);
  all[1] = x;
  int c = all[1].b[1] == 9;
  assert((c ? x : y).a == 1 && (c ? y : x).a == 4);
  y = c ? all[0] : all[1];
  assert(y.b[1] == 3);
  x = (struct pair){.b = {x.a, 8}};
  assert(x.a == 0 && x.b[0] == 1 && x.b[1] == 8);
#ifdef TWIN
  y.a = 5;
  assert(all[0].a == 5);
#endif
  return 0;
}
