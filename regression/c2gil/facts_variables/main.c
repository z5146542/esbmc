struct pair
{
  int first, second;
};

/* the variables that an annotation can name, each once, with its type in C */
int sum(unsigned n, struct pair start, unsigned char bytes[4])
{
  long unseen = 0;
  unsigned short s = start.first;
  int seen[2] = {0, 0}, taken = 1, *p = &taken;
  __builtin_annot("invariant: s");
  for (int n = 0; n < 4; n++)
    s += bytes[n];
  {
    _Bool more = *p;
    __builtin_annot("in a block");
    seen[0] = more;
  }
  {
    long later = 1;
    unseen += later;
  }
  return s + seen[0] + unseen;
}

int without(int n)
{
  int m = n;
  return m;
}

double refused(int n)
{
  __builtin_annot("in a function without a translation");
  return n * 0.5;
}
