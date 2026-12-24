#include <stdint.h>
struct bits
{
  unsigned b : 3;
};
int main(void)
{
  uintptr_t a = 1;
  __int128 b = 2;
  int *p = (int *)16l;
  long c = 7;
  int *q = (int *)c;
  return 0;
}
