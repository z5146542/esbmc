int f(int n)
{
  int w[n][n];
  int (*row)[n] = w;
  double d[2];
  return row[1][0];
}
int main(void)
{
  return f(2);
}
