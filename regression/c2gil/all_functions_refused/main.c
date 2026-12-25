void exit(int);
double third(double x)
{
  return x / 3;
}
int sum(int n, ...)
{
  return n;
}
int calls_sum(int a)
{
  return sum(a, 2);
}
int one(int a)
{
  return a + 1;
}
void two_places(void)
{
  __asm__("nop");
  exit(1);
}
