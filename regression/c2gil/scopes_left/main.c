void set(int *p);
int leave(int n)
{
  int a;
  set(&a);
  while (n)
  {
    int b;
    set(&b);
    if (n == 1)
      break;
    if (n == 2)
      return b;
    if (n == 3)
      goto out;
    n--;
  }
out:
  return 0;
}
void set(int *p)
{
  *p = 1;
}
int main(void)
{
  return leave(4);
}
