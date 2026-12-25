// The elements of an array without an initial value hold nothing.
int main(void)
{
  int a[3];
  a[1] = 4;
#ifdef TWIN
  return a[0] - 4;
#endif
  return a[1] - 4;
}
