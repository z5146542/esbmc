// A structure as a parameter and as a result: the callee has a copy of its own.
#include <assert.h>
struct pair { int a; long b[2]; };
static int changes(struct pair x, struct pair *of)
{
  x.a = 7;
  of->b[0] = 8;
  return x.a + x.b[0];
}
static struct pair make(int a)
{
  struct pair x = {a, {a + 1, a + 2}};
  if (a > 5)
    return x;
  x.a = 0;
  return a > 3 ? x : (struct pair){100};
}
static struct pair swap(struct pair x)
{
  return (struct pair){x.b[0], {x.a}};
}
int main(void)
{
  struct pair x = make(6);
  assert(x.a == 6 && x.b[1] == 8);
  assert(changes(x, &x) == 14 && x.a == 6 && x.b[0] == 8);
  assert(make(4).a == 0 && make(4).b[1] == 6 && make(1).a == 100);
  x = swap(swap(make(9)));
  assert(x.a == 9 && x.b[0] == 10);
  make(3);
#ifdef TWIN
  changes(x, &x);
  assert(x.a == 7);
#endif
#ifdef TWIN2
  assert(swap(x).b[1] == 11);
#endif
  return 0;
}
