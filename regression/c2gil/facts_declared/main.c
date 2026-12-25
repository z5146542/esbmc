#include <stdlib.h>

struct node
{
  int data;
};

int get(struct node *n, int);
struct node make(void);
int varies(int n, ...);
int only_named(void);

int calls(struct node *n)
{
  if (0)
    get(n, 0);
  free(n);
  return get(n, 1) + make().data;
}

int not_called(int n)
{
  return sizeof(only_named()) + n;
}

int varying(int n)
{
  return varies(n, 1);
}
