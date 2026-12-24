#include <string.h>
int main(void)
{
  int x;
  memset(&x, 'a', sizeof x);
  return x;
}
