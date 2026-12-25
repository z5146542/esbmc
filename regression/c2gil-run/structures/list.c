// A list: a structure with a pointer to one of its kind.
#include <assert.h>
#include <stdlib.h>
struct node { int value; struct node *next; };
static struct node *push(struct node *on, int value)
{
  struct node *n = malloc(sizeof *n);
  *n = (struct node){value, on};
  return n;
}
int main(void)
{
  struct node *l = push(push(push(NULL, 1), 2), 3);
  int all = 0;
  for (struct node *n = l; n; n = n->next)
    all = 10 * all + n->value;
  assert(all == 321);
  while (l)
  {
    struct node *next = l->next;
    free(l);
#ifdef TWIN
    next = l->next;
#endif
    l = next;
  }
  return 0;
}
