int nested(int a, int b)
{
  int s = 0;
  __builtin_annot("of the outer loop");
  do
  {
    while (s < b)
      s++;
  } while (s++ < a);
  return s;
}

int with_goto(int a, int b)
{
  int s = 0;
again:
  for (; s < b; s++)
    if (s == 7)
      continue;
  if (s < a)
    goto again;
  return s;
}

int main(void)
{
  return nested(1, 2) + with_goto(1, 2);
}
