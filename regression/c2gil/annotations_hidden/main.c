int f(int n)
{
  int k = 1;
  {
    int n = 2;
    __builtin_annot("inner n");
    n = k;
  }
  __builtin_annot("outer n, inner k at the loop");
  for (int k = 0; k < n; k++)
    ;
  {
    static int other;
    typedef int number;
    int g(int k);
    __builtin_annot("hides nothing");
    k = other + (number)1;
  }
  return n + k;
}

int main(void)
{
  int n = 3;
  {
    static int n = 4; // no annotation in this function
    n++;
  }
  return f(n);
}
