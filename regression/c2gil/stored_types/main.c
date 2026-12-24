enum colour { red, green };
enum sign { minus = -1, plus };
struct pair { _Bool flag; long wide; };
int given = 5;
static char letter(void)
{
  return 'l';
}
static int parameter(unsigned short u)
{
  unsigned short *p = &u;
  return *p;
}
int main(void)
{
  int i = 0, unset, *pi = &i, **pp = &pi;
  char c, *pc = &c;
  enum colour colour, *pcolour = &colour;
  enum sign sign, *psign = &sign;
  struct pair pair, *ppair = &pair;
  *pi = unset;
  *pp = &i;
  *pc = letter();
  *pcolour = green;
  *psign = plus;
  ppair->flag = i;
  ppair->wide = i;
  short shorts[2] = {1, 2};
  shorts[1] += i;
  return parameter(3) + given;
}
