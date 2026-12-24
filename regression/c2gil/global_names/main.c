int count;
int first(void)
{
  static int count = 1;
  return ++count;
}
int second(void)
{
  static int count = 2;
  int local = count, *p = &local;
  return *p;
}
int main(void)
{
  if (count++ < 2)
    return main();
  int string = first();
  return string + second();
}
