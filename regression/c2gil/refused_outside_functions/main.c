/* It would run without a call, so it is no matter of one function. */
__attribute__((constructor)) void before(void)
{
}
double third(double x)
{
  return x / 3;
}
