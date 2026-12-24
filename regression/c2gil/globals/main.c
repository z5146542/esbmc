int zero;
static int given = 5;
extern int later;
int twice(int k)
{
  given = 1;
  return 2 * k;
}
int main(void)
{
  given = twice(given);
  zero += later;
  return zero;
}
int later = 7;
int never = 8;
