struct in
{
  char c;
  short s;
};
struct pair
{
  int a;
  struct in i;
  long l;
};
int main(void)
{
  struct pair x = {1, {2, 3}, 4}, y, *p = &y;
  y = x;
  p->i.s = 5;
  p++;
  return y.a;
}
