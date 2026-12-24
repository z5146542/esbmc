int main(void)
{
  unsigned a = 7;
  int c = __builtin_popcount(a);
  c = __builtin_bswap32(a);
  return c;
}
