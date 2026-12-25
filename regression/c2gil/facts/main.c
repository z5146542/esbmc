#include <stdbool.h>
#include <stddef.h>

struct pair
{
  char c;
  struct pair *next;
};
struct flags
{
  unsigned low : 3;
  bool flag;
};
struct unknown;
typedef struct
{
  int x;
} untagged;
union word
{
  long whole;
  unsigned char bytes[8];
};
struct odd
{
  int i;
  _Alignas(16) char c;
} __attribute__((packed));
struct twice
{
  int x;
};
struct all
{
  struct pair pairs[2][3];
  union word u;
  untagged t;
  struct
  {
    short s;
  };
  struct unknown *hidden;
  struct flags flags;
  int (*f)(int);
  double d;
};

int count = 3;
static const struct pair first = {'a'};
int never_used;

static int next(void)
{
  static unsigned count;
  return ++count;
}

const char *text(struct all *in, struct pair by_value, int n, int vla[n][n])
{
  int gil = n;
  return in->u.whole + by_value.c + gil > count + first.c ? "a\377" : NULL;
}

void renamed(void *unused, bool proc)
{
}

int main(void)
{
  struct twice
  {
    char c;
  } local = {1};
  return next() + local.c + sizeof(L"b") + *L"b";
}
