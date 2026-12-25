/* A value that no return gives can be left, but not used. */
int f(int x)
{
  if (x)
    return 1;
}

int main(void)
{
  int r = f(1);
  f(0);
#ifdef TWIN
  r = f(0) + 1;
#endif
  return r - 1;
}
