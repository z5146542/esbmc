#include <assert.h>
// Global variables of each type: a value given or zero, a change that every function sees, addresses of others and of what comes later.
enum colour { RED = 3 };
union either { char c; long l; };
struct pair { char c; int i; };
int zero, given = 5, sum = 3 + 4 * 2, chosen = sizeof(int) == 4 ? 7 : 8;
int tentative; int tentative = 6; int tentative;
unsigned char narrow = 200;
_Bool truth = 7;
enum colour colour = RED;
long wide = -5;
int part[10] = {[3] = 7}, rows[2][3] = {{1}, {2, 3}};
char bytes[5] = "ab";
struct pair nested[2] = {{1, 2}, {.i = 4}}, lone;
union either both = {.l = 5};
int big[100];
extern int later;
float unused = 1.5f; // floating point has no translation, and no function uses this
void grow(void) { given++; part[4] = given; nested[1].c = 9; later += given; }
int main(void)
{
  extern int zero;
  assert(zero == 0 && given == 5 && sum == 11 && chosen == 7 && tentative == 6);
  assert(narrow == 200 && truth == 1 && colour == RED && wide == -5);
  assert(part[2] == 0 && part[3] == 7 && rows[0][1] == 0 && rows[1][1] == 3);
  assert(bytes[1] == 'b' && bytes[4] == 0 && nested[0].c == 1 && nested[1].i == 4 && lone.i == 0);
  assert(both.c == 5 && big[99] == 0 && later == 10);
  zero = 1;
  grow();
  narrow += 100;
  lone.c = nested[1].c;
  lone.i = nested[1].i;
#ifdef TWIN
  assert(given == 5);
#else
  assert(given == 6 && part[4] == 6 && later == 16 && narrow == 44 && lone.c == 9 && lone.i == 4 && zero == 1);
#endif
  return 0;
}
int later = 10;
