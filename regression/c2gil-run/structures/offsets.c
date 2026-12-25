#include <assert.h>
#include <stddef.h>
// clang computes offsetof, _Alignof and a constant sizeof, also for a type that ESBMC lays out otherwise and that no object has.
struct odd { int i; _Alignas(16) char c; } __attribute__((packed));
struct outer { char f; struct odd o[3]; };
enum { SIZE = sizeof(struct odd) };
int main(void)
{
  char size[SIZE], at[offsetof(struct odd, c)];
  assert(SIZE == 32 && offsetof(struct odd, c) == 16 && _Alignof(struct odd) == 16);
  assert(offsetof(struct outer, o[2].c) == 96 && sizeof size == 32 && sizeof at == 16);
#ifdef TWIN
  assert(offsetof(struct odd, c) == 4);
#endif
  return 0;
}
