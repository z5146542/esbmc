#ifndef ESBMC_GOTO2GIL_GIL_H
#define ESBMC_GOTO2GIL_GIL_H

#include <big-int/bigint.hh>

#include <string>
#include <vector>

/// The part of GIL, Gillian's input language, that the translator produces, as
/// data. Only print() knows how any of it is spelled.
namespace gil
{
struct exprt
{
  enum class kindt
  {
    integer,
    string,
    boolean,
    undefined,
    variable,
    list,
    logical_not,
    conjunction,
    at_most
  };

  kindt kind;
  BigInt number;               // integer, boolean (0 or 1)
  std::string text;            // string, variable
  std::vector<exprt> operands; // the rest
};

exprt integer(const BigInt &n);
exprt string(const std::string &s);
exprt boolean(bool b);
exprt undefined();
exprt variable(const std::string &name);
exprt list(const std::vector<exprt> &elements);
exprt logical_not(const exprt &e);
exprt conjunction(const exprt &a, const exprt &b);
/// a <= b, on integers
exprt at_most(const exprt &a, const exprt &b);

struct commandt
{
  enum class kindt
  {
    skip,
    assign,      // target := operands[0]
    call,        // target := "callee"(operands)
    action,      // target := [callee](operands)
    fresh,       // target := a value that nothing is known of
    assume_int,  // assume that target is an integer
    assume,      // assume (operands[0])
    assert_,     // assert (operands[0])
    jump,        // goto then_label
    conditional, // goto [operands[0]] then_label else_label
    return_
  };

  kindt kind = kindt::skip;
  std::string target;
  std::string callee;
  std::vector<exprt> operands;
  std::string then_label;
  std::string else_label;
  /// The labels in front of the command. GIL allows one, so print() puts each
  /// further one on a skip of its own.
  std::vector<std::string> labels;
  /// The line of the C file that the command is of, or 0
  unsigned line = 0;
};

struct proct
{
  std::string name;
  std::vector<std::string> parameters;
  std::vector<commandt> commands;
};

struct programt
{
  std::vector<std::string> imports;
  std::vector<proct> procs;
};
} // namespace gil

#endif
