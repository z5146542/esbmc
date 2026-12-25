// An array's block goes with its scope.
int main(void)
{
  int *p;
  int keep[2] = {1, 2};
  {
    int a[2] = {3, 4};
    p = a;
    keep[0] = *p;
  }
#ifndef TWIN
  p = keep;
#endif
  return p[0] - 3;
}
