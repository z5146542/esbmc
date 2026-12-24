struct pair
{
  char c;
  int i;
};
extern int later[];
int big[1000] = {[999] = 4};
struct pair pairs[2] = {{0, 5}};
int *ahead = &later[1], *nothing = 0;
_Bool truth = 6;
struct node
{
  struct node *next;
} self = {&self};
int later[3] = {0, 7};
int main(void)
{
  return big[1] + pairs[1].i + *ahead + !nothing + truth + (self.next == &self);
}
