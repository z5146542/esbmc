#include <assert.h>
// Under an input, for wpst: a table of constants and a variable that one path changes.
int nondet_int(void);
const int table[4] = {3, 1, 4, 1};
int largest;
int main(void)
{
  int k = nondet_int();
  if (k >= 0 && k < 4 && table[k] > largest)
    largest = table[k];
#ifdef TWIN
  assert(largest < 4);
#else
  assert(largest <= 4 && (largest != 3 || k == 0));
#endif
  return 0;
}
