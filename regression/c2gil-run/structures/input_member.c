// A structure of inputs, copied and compared.
#include <assert.h>
int nondet_int(void);
short nondet_short(void);
struct s { short a; int v[2]; };
static struct s ordered(struct s x)
{
  if (x.v[0] > x.v[1])
  {
    int t = x.v[0];
    x.v[0] = x.v[1];
    x.v[1] = t;
  }
  return x;
}
int main(void)
{
  struct s x = {nondet_short(), {nondet_int(), nondet_int()}}, y = ordered(x);
  assert(y.v[0] <= y.v[1] && y.a == x.a);
  assert(y.v[0] == x.v[0] || y.v[0] == x.v[1]);
#ifdef TWIN
  assert(y.v[0] == x.v[0]);
#endif
  return 0;
}
