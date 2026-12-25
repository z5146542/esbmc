// Wide and UTF-8 literals.
#include <assert.h>
#include <stddef.h>
int main(void)
{
  const wchar_t *w = L"a\x263a";
  wchar_t v[] = L"xy";
  const unsigned char *u = (const unsigned char *)u8"\u00e9";
  assert(w[0] == 'a' && w[1] == 0x263a && w[2] == 0 && sizeof L"ab" == 3 * sizeof(wchar_t));
  assert(v[1] == 'y' && sizeof v == 12);
  assert(u[0] == 0xc3 && u[1] == 0xa9 && u[2] == 0);
#ifdef TWIN
  assert(w[1] == 0x263b);
#endif
  return 0;
}
