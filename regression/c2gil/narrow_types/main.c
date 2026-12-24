#include <stdbool.h>
#include <stdlib.h>
int main(void)
{
  char *c = malloc(1);
  bool *b = malloc(1);
  *c = 200;
  *b = *c;
  *c += 1;
  return *b;
}
