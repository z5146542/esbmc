typedef const int fixed;
const int one = 1;
fixed two = 2;
const int numbers[2] = {3, 4};
fixed rows[1][2] = {{5, 6}};
const struct pair
{
  int a, b;
} pair = {7, 8}, pairs[1] = {{7, 8}};
struct mixed
{
  const int a;
} mixed = {9};
const int *pointer = &one;
int variable;
int *const fixed_pointer = &variable;
const int *unnamed = (const int[]){10};
int *changeable = (int[]){11};
int main(void)
{
  static const char inside = 'a';
  static const struct pair kept = {1, 2};
#define DECLARED static const struct pair in_macro = {1, 2};
  DECLARED
  return one + two + numbers[1] + rows[0][1] + pair.b + mixed.a + *pointer +
         *fixed_pointer + inside + *unnamed + kept.a +
         pairs[0].a + in_macro.a +
         *changeable;
}
