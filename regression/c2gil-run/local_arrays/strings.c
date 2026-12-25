// A string as the initial value of a local array is its bytes and zeros.
#include <assert.h>
#include <string.h>
int main(void)
{
  char s[] = "ab";
  char t[6] = "cde";
  char u[2] = "xy";
  char raw[4];
  assert(sizeof s == 3 && s[0] == 'a' && s[1] == 'b' && s[2] == 0);
  assert(t[2] == 'e' && t[3] == 0 && t[5] == 0 && u[1] == 'y');
  memcpy(raw, s, 3);
  s[0] = 'z';
  assert(raw[0] == 'a' && raw[2] == 0 && s[0] == 'z');
#ifdef TWIN
  assert(raw[3] == 0);
#endif
  return 0;
}
