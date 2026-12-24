int first(int *p)
{
  return *p;
}
int main(void)
{
  int a[3] = {7, 8};
  char s[] = "x";
  int m[2][3];
  int i = 1;
  m[i][2] = a[1];
  return first(a) + s[1];
}
