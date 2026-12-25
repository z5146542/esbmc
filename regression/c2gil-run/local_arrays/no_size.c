// The size of an array has to be more than 0.
static int f(int n)
{
  int v[n];
  v[0] = 0;
  return v[0];
}
int main(void)
{
  int n = 2;
#ifdef TWIN
  n = 0;
#endif
#ifdef TWIN2
  n = -1;
#endif
  return f(n);
}
