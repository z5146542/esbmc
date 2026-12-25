// The block of a structure goes with its scope, and that of a parameter with the call.
struct s { int a, b; };
static int *inside(struct s x)
{
#ifdef TWIN
  return &x.b;
#endif
  return 0;
}
int main(void)
{
  struct s x = {1, 2};
  int *p = inside(x);
  return p ? *p - 2 : 0;
}
