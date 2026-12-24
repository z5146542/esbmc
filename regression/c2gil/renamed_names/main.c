#include <stdlib.h>
/* The prelude renames these too, the same at each use. */
int sum(int malloc, int realloc)
{
  int free = malloc, exit = realloc;
  return free + exit;
}
int main(void)
{
  return sum(1, 2);
}
