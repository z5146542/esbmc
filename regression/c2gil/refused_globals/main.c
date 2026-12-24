extern int nowhere;
int *to_nowhere = &nowhere;
_Thread_local int own;
int weak __attribute__((weak)) = 1;
int *to_weak = &weak;
int function(void)
{
  return 1;
}
int (*pointer)(void) = function;
float half = 0.5f;
struct bits
{
  int x : 3;
} bits = {1};
struct flexible
{
  int n;
  char data[];
} flexible = {1, {2}};
struct odd
{
  int i;
  _Alignas(16) char c;
} __attribute__((packed)) odd;
const struct bits *constant = &(const struct bits){0};
int *unused = &nowhere;
_Thread_local int unused_own;
float unused_half = 0.5f;
int chosen = 1 + _Generic(1, int : 1, long : 2);
struct pair
{
  int first, second;
} pair = {1, .second = 2 ?: 3};
int unused_chosen = _Generic(1, int : 1, long : 2);
int main(void)
{
  int n = *to_nowhere + own + *to_weak + (pointer != 0) + (half > 0) + flexible.n;
  n += sizeof(bits = bits);
  n += nowhere;
  n += chosen + pair.second;
  n += weak;
  bits = bits;
  return n + odd.i + (constant != 0);
}
