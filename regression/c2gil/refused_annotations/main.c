const char *text = "a";

int f(int n)
{
  __builtin_annot(text);
  __builtin_annot(L"wide");
  return n;
}

int g(int n)
{
  __builtin_annot("a");
  {
    static int n = 1;
    n++;
  }
  {
    enum
    {
      n = 4
    };
  }
  {
    extern int n;
  }
  return n;
}

int h(int n)
{
  {
    typedef int n;
    __builtin_annot("b");
  }
  return n;
}

int main(void)
{
  return f(1) + g(2) + h(3);
}
