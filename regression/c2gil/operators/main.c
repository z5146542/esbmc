int quotient(int a, int b) { return a / b; }
unsigned remainder_(unsigned a, unsigned b) { return a % b; }
int or_(int a, int b) { return a | b; }
int xor_(int a, int b) { return a ^ b; }
int right(int a, long b) { return a >> b; }
unsigned long right_unsigned(unsigned long a, int b) { return a >> b; }
int complement(int a) { return ~a; }
unsigned complement_unsigned(unsigned a) { return ~a; }
unsigned char narrow(unsigned char c, int i)
{
  c >>= i;
  return c;
}
int main(void)
{
  return quotient(7, 2) + remainder_(7, 2) + or_(1, 2) + xor_(1, 3) +
         right(-8, 1) + right_unsigned(8, 1) + complement(1) +
         complement_unsigned(1) + narrow(200, 1);
}
