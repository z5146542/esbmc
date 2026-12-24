struct odd
{
  int i;
  _Alignas(16) char c;
} __attribute__((packed));
struct packed
{
  char c;
  int i;
} __attribute__((packed));
int first(int *p)
{
  return *p;
}
int main(void)
{
  struct packed good = {1, 2};
  struct odd *p = 0;
  p++;
  struct odd x;
  return sizeof(struct odd) + good.i + first((int *)p);
}
