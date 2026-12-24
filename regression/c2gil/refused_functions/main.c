int nondet_into(int *p);
int nondet_int(void);
void __ESBMC_assume(_Bool);
void set_unexpected(void (*f)(void));
void reach_error(void)
{
}
void nothing(void)
{
}
int main(void)
{
  int x = nondet_int();
  __ESBMC_assume(x == 0);
  nothing();
  nondet_into(&x);
  set_unexpected(nothing);
  reach_error();
  x += __builtin_popcount(3);
  x += __builtin_expect(x, 1);
  return x;
}
