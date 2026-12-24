void set(int *p)
{
  *p = 2;
}
int parameter(int x)
{
  set(&x);
  return x;
}
int through_pointer(int *p, int y)
{
  set(&p[1]);
  set(&*p);
  return y;
}
int main(void)
{
  int x, y = 1;
  set(&x);
  return x + y + parameter(1) + through_pointer(&x, y);
}
