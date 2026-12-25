#include <stdlib.h>
// free() of a local is an error in C at the call, line 9. Here it is one where x ends, line 13.
int main(void)
{
  int x = 1;
#ifdef TWIN
  int *p = malloc(sizeof *p);
#else
  int *p = &x;
#endif
  free(p);
  int *q = &x;
  return 0;
}
