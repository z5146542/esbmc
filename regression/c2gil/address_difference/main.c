int main(void)
{
  unsigned long a = 5, b = 7;
  long c = 1, d = 2;
  int i = 3, j = 4;
  /* The two operands can be addresses, and the difference has its C type. */
  a = a - b;
  c = c - d;
  /* These cannot. */
  a = a - 1;
  i = i - j;
  return 0;
}
