void done(int *p);
__attribute__((constructor)) void before(void);
void before(void)
{
}
int reads(__cheri_input int *p)
{
  return *p;
}
void unreached(void)
{
  __asm__("nop");
}
int main(void)
{
  int x = 1;
  x = reads(&x);
  __attribute__((cleanup(done))) int y = 2;
  register int z __asm__("a0");
  __asm__("" : "+r"(x));
  __builtin_assume(x > 1);
  return x;
}
void done(int *p)
{
  *p = 0;
}
