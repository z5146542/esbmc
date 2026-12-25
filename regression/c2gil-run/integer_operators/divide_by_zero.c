/* A zero divisor, and with a twin the remainder by it; the other twin has a divisor. */
int main(void)
{
  unsigned long a = 5;
#ifdef TWIN
  int b = 1;
#else
  int b = 0;
#endif
#ifdef TWIN2
  return a % b;
#else
  return a / b;
#endif
}
