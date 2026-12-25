static int count = 1;
int get(int n);

static int used(int n)
{
  return n + count;
}

int not_reached(int n)
{
  return get(n);
}

int main(void)
{
  return used(1);
}
