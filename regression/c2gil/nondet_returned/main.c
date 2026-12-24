int nondet_int();
int f(void)
{
  return nondet_int();
}
int main(void)
{
  return f();
}
