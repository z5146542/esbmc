int reads(__cheri_input int *p)
{
  return *p;
}
int main(void)
{
  int x = 1;
  const volatile int *restrict fine = &x;
  x = reads(&x) + *fine;
  __cheri_output int *out[2];
  _Atomic int *shared = 0;
  *out[0] = 1;
  return *shared;
}
