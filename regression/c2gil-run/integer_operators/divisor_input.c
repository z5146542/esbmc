int nondet_int();

/* A divisor that is only known to be small: 0 is one of its values. */
int main(void)
{
  int b = nondet_int();
  __ESBMC_assume(b >= -2 && b <= 2);
#ifdef TWIN
  if (b == 0)
    return 0;
#endif
  return 100 / b;
}
