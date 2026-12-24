#include <stdlib.h>
void f(int **pp)
{
  free(*pp);
  free(*pp);
}
int main(void)
{
  int **pp = malloc(sizeof(int *));
  *pp = malloc(4);
  f(pp);
  return 0;
}
