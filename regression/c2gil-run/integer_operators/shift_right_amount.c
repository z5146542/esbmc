/* An amount as great as the width, and in the twin a negative one. The amount's own type does not count. */
int main(void)
{
  int a = 1;
#ifdef TWIN
  long n = -1;
#elif defined TWIN2
  long n = 4294967297;
#else
  long n = 32;
#endif
  return a >> n;
}
