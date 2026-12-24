int main(void)
{
  unsigned short v = 1;
  int i = -1;
  long l = 3;
  /* In int, and then back to unsigned short. */
  v -= i;
  /* In long. */
  v += l;
  return v;
}
