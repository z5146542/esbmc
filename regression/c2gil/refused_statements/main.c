int main(void)
{
  int x = 1, *p = &x;
  int unreached(int);
  x += ({
    int y = 1;
    y;
  });
  x += __real__ *p;
  x += _Generic(x, int : 1, long : 2);
  x += x ?: 3;
  _Static_assert(_Generic(1, int : 1, long : 0), "not translated");
  return x;
}
int unreached(int x)
{
  return ({ x; });
}
