#include <stdlib.h>
int main(void)
{
  int **pp = malloc(sizeof(int *));
  *pp = malloc(sizeof(int));
  **pp = 7;
  return 0;
}
