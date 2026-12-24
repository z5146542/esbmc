/* A variable is the same one until its block ends, also after a jump back over
   its declaration. The front end ends it there, and makes another. */
void set(int *p, int v);
int nondet_int(void);

int refused(int n)
{
again:;
  int x = n, a[2] = {n, n};
  int *p = &x;
  if (nondet_int())
    goto again; /* line 12: a and x, and not p */
  {
  inner:;
    int x = n;
    p = &x;
    if (nondet_int())
      goto inner; /* line 18: this x */
    if (nondet_int())
      goto again; /* line 20: the outer a and x, and not this x */
  }
  return *p + a[0];
}

#define DECLARE(name) int name = n; p = &name
int macro(int n)
{
  int *p;
again:;
  DECLARE(in_macro);
  if (*p < 3)
    goto again;
  return *p;
}

int main(void)
{
  return refused(1) + macro(1);
}
