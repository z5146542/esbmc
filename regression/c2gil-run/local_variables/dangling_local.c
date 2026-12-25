int *address(int *p, int early)
{
  int x = 5;
  int *q = &x;
  if (early)
    return early == 1 ? q : p;
  *p = x;
  return p;
}

/* A local's address used after an early return; in the twin the function returns the other one. */
int main(void)
{
  int y = 1;
#ifdef TWIN
  int *p = address(&y, 2);
#else
  int *p = address(&y, 1);
#endif
  return *p;
}
