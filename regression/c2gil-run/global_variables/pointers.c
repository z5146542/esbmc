#include <assert.h>
// Global pointers: to a variable, to one defined later, into an array, past its end, to a compound literal, and NULL.
struct node { int value; struct node *next; };
extern int later;
int numbers[4] = {1, 2, 3, 4}, *second = &numbers[1], *end = numbers + 4, *ahead = &later, *null, *literal = (int[]){5, 6};
struct node last = {30, 0}, first = {10, &last};
struct node *list = &(struct node){1, &first};
long distance = &numbers[3] - &numbers[1];
int later = 9;
int main(void)
{
  int sum = 0;
  for (int *p = second; p != end; p++)
    sum += *p;
  assert(sum == 9 && *ahead == 9 && !null && literal[1] == 6 && distance == 2);
  sum = 0;
  for (struct node *n = list; n; n = n->next)
    sum += n->value;
#ifdef TWIN
  assert(sum == 40);
#else
  assert(sum == 41);
#endif
#ifdef TWIN2
  *end = 1;
#endif
  null = second;
  *null = 7;
  assert(numbers[1] == 7);
  return 0;
}
