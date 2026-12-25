// A member without a value, and padding, hold nothing. To copy them is no error.
struct s { char c; int i; };
static struct s partly(void)
{
  struct s x;
  x.c = 1;
  return x;
}
int main(void)
{
  struct s x = partly(), y = x;
#ifdef TWIN
  return y.i + 1;
#endif
#ifdef TWIN2
  struct s z = {1, 2};
  return ((char *)&z)[1] + 1;
#endif
  return y.c - 1;
}
