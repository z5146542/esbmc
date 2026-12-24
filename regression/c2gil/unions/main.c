union word
{
  int i;
  unsigned char b[4];
  short h[2];
};
int main(void)
{
  union word x = {.h = {1, 2}};
  x.b[1] = 3;
  return x.i;
}
