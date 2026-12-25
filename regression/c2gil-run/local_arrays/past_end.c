// One past the last element may be computed, and not used.
int main(void)
{
  int a[3] = {1, 2, 3};
  int *end = a + 3;
#ifdef TWIN
  return *end;
#endif
#ifdef TWIN2
  a[-1] = 0;
#endif
  return end[-1] - 3;
}
