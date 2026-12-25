#include <stdlib.h>

struct pair
{
  int first, second;
};

int sum(int n, struct pair start, int *out)
{
  int s = start.first, seen[2];
  seen[0] = 0;
  __builtin_annot("invariant: \"s\" \\ is"
                  " bound\n\tand j");
  for (int j = 0; j < n; j++)
  {
    __builtin_annot("in the body");
    s += j;
    seen[0] = j;
  }
  __builtin_annot("a branch follows");
  if (s)
    s--;
  while (s > 10)
    s--;
  __builtin_annot("free changes it");
  while (n--)
    free(out);
  __builtin_annot("no loop");
  return s + seen[0];
}

int main(void)
{
  struct pair p = {1, 2};
  const char *text = "of the program";
  __builtin_annot("not of the program");
  return sum(0, p, 0) + text[0];
}
