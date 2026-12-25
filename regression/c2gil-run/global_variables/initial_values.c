#include <stdlib.h>
#include <string.h>
struct node { struct node *next; int v; char tag[4]; };
int n = 5;
int zero;
int *p = &n;
int *q;
const int k = 7;
char t[] = "abc";
const char *s = "abc";
const char *s2 = "abc";
static struct node tail = { 0, 2, "t" };
struct node head = { &tail, 1, "h" };
int arr[4] = { 1, 0, 3 };
int later_user(void);
int *fwd = &arr[2];
static int counter(void) { static int c = 10; c++; return c; }
int main(void)
{
  if (q != 0) return 1;
  if (*p != 5) return 2;
  if (head.next->v != 2) return 3;
  if (t[3] != 0 || s[1] != 'b') return 4;
  if (s != s2) return 5;
  if (*fwd != 3) return 6;
  counter();
  if (counter() != 12) return 7;
  t[0] = 'x';
  memset(arr, 0, sizeof arr);
  return zero + k - 7;
}
