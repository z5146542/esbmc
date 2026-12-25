void nothing(int *p) {}

/* A local that is in memory and has no value yet; in the twin it has one. */
int main(void)
{
  int x;
  nothing(&x);
#ifdef TWIN
  x = 3;
#endif
  return x + 1;
}
