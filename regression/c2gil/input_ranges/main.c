short nondet_short(void);
long nondet_long(void);
_Bool nondet_bool(void);
int main(void)
{
  short s = nondet_short();
  long l = nondet_long();
  _Bool b = nondet_bool();
  return 0;
}
