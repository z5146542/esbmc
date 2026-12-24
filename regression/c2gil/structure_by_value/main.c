struct pair
{
  int a, b;
};
struct pair next(struct pair x)
{
  x.a++;
  return x;
}
int main(void)
{
  struct pair x = {1, 2};
  x = next(x);
  return x.a;
}
