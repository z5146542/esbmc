struct pair
{
  int a, b;
};
struct pair make(int a)
{
  struct pair x = {a, a};
  return x;
}
int main(void)
{
  int all = 0;
  for (int i = 0; i < 2; i++)
    all += i && make(i).a;
  return all;
}
