#include "list.h"
/* There is no main(). Of a header it is what the file's functions reach. */
int count = 3;
static int step(int x)
{
  return next(x) + count;
}
const char *name(void)
{
  return "ab";
}
