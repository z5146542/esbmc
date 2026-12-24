/* Jumps back that have a translation: over a variable that is not in memory, an
   array whose size is computed there, and out of a block or after it; to a label
   after the declaration; and from after a block into it. */
int nondet_int(void);

int jumps(int n)
{
  int before = n, *p = &before;
again:;
  int never_in_memory = n;
  int run_time_size[n];
  run_time_size[0] = n;
  {
    int ended = n;
    p = &ended;
    if (nondet_int())
      goto again;
  }
  if (nondet_int())
    goto again;
  if (nondet_int())
    goto past;
  int after = n;
  p = &after;
past:
  p = &before;
  {
  inside:;
    int in_the_block_again = n;
    p = &in_the_block_again;
  }
  if (nondet_int())
    goto inside;
  p = &before;
  for (int i = 0; i < n; i++)
  {
  in_loop:;
    p = &i;
    if (nondet_int())
      goto in_loop;
  }
  p = &before;
  return *p + never_in_memory + run_time_size[0];
}

int main(void)
{
  return jumps(1);
}
