const char *global = "ab";
int length(const char *s);
int main(void)
{
  const char *same = "ab";
  const char *more = "ab\0c\"";
  const int *wide = (const int *)L"xy";
  char copy[] = "ab";
  return same[0] + "ab"[1] + more[3] + wide[1] + copy[0] + length("ab") +
         sizeof "unused";
}
int length(const char *s)
{
  int n = 0;
  while (s[n])
    n++;
  return n;
}
