__attribute__((weak)) int weak(void)
{
  return 1;
}
__attribute__((const)) int promises(int *p)
{
  return *p;
}
__attribute__((alias("weak"))) int other(void);
__attribute__((alias("weak"))) int abort(void);
__attribute__((weak)) int unreached(void)
{
  return 1;
}
typedef int often __attribute__((aligned(8)));
int main(void)
{
  int x = weak() + promises(&x);
  enum __attribute__((packed)) small
  {
    ONE
  } y = ONE;
#pragma unroll 2
  for (int i = 0; i < 4; i++)
    x++;
  return x + other() + abort();
}
