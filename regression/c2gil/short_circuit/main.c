int f(int *p)
{
  return p && *p;
}
int g(int *p)
{
  return !p || *p;
}
int h(int *p)
{
  return p ? *p : 0;
}
int main(void)
{
  return f(0) + g(0) + h(0);
}
