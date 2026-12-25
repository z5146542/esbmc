#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

/* What each type keeps when it is stored and loaded. */
int main(void)
{
  int8_t *a = malloc(1);
  *a = -1;
  assert(*a == -1 && *(uint8_t *)a == 255);
  uint16_t *b = malloc(2);
  *b = 65535;
  assert(*b == 65535 && *(int16_t *)b == -1);
  uint32_t *c = malloc(4);
  *c = 4294967295u;
  assert(*c == 4294967295u && *(int32_t *)c == -1);
  uint64_t *d = malloc(8);
  *d = 18446744073709551615ul;
  assert(*d == 18446744073709551615ul && *(int64_t *)d == -1);
  char *e = malloc(1);
  *e = 200;
  assert(*e == 200);
  bool *f = malloc(sizeof(bool));
  *f = 7;
  assert(*f == 1 && *f && *(uint8_t *)f == 1);
  bool g = *f, h = !g;
  *f = h;
  assert(!*f);
#ifdef TWIN
  *(uint32_t *)b = 0;
#endif
  return 0;
}
