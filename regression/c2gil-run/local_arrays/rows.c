// An array of arrays, a pointer to a row and a parameter that is one.
#include <assert.h>
static int sum(int row[3])
{
  return row[0] + row[1] + row[2];
}
static int corner(int m[][3], int i)
{
  return m[i][2];
}
int main(void)
{
  int m[2][3] = {{1}, {4, 5, 6}};
  int (*row)[3] = &m[1];
  int i = 1;
  m[0][i + 1] = 7;
  assert(sum(m[0]) == 8 && sum(m[i]) == 15);
  assert((*row)[0] == 4 && row[0][1] == 5 && corner(m, i) == 6);
  assert(&m[1][0] - &m[0][0] == 3 && sizeof m == 24 && sizeof m[0] == 12);
#ifdef TWIN
  return m[2][0];
#endif
#ifdef TWIN2
  // Past the row and inside the array: C has no such element, and the bounds
  // of the capability are the array's.
  return m[0][3] - 4;
#endif
  return 0;
}
