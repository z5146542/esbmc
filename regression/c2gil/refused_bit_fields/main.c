struct bits
{
  unsigned a : 3;
  _Bool b : 1;
  int whole;
};
int main(void)
{
  struct bits x;
  x.whole = 1;
  x.b = 1;
  struct bits y = {1};
  return x.whole;
}
