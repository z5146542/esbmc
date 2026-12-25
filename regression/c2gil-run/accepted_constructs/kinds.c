#include <assert.h>
#include <stdint.h>
int nondet_int(void);
int range(int x) { switch (x) { case 1 ... 3: return 1; case 7: return 2; } return 0; }
int empty(int n) { ; for (;;) { if (n-- == 0) break; continue; } return n; }
struct s { int a[3]; char c; };
enum e { A, B = 7, C };
int main(void)
{
  int x = 5, *p = &x, *null = 0;
  _Bool b = p, c = null;
  assert(b && !c && !null && p);
  assert(__extension__ x == 5);
  assert(_Alignof(long) == 8 && _Alignof(char) == 1 && __alignof__(void *) == 16 && _Alignof(struct s) == 4);
  assert(range(1) == 1 && range(2) == 1 && range(3) == 1 && range(4) == 0 && range(7) == 2);
  struct s y = {.c = 'z', .a = {[1] = 4}};
  assert(y.a[0] == 0 && y.a[1] == 4 && y.a[2] == 0 && y.c == 'z' && 1[y.a] == 4);
  assert(C == 8 && sizeof(enum e) == 4 && empty(3) == -1);
  long d = (long)(p + 1) - (long)p;
  assert(d == 4);
  int n = 4;
  int v[n];
  assert(sizeof v == 16 && sizeof(v[0]) == 4 && sizeof(int[n]) == 16);
  assert((x > 4 ? 1 : 2) == 1);
#ifdef TWIN
  assert(range(3) == 0);
#endif
  return 0;
}
