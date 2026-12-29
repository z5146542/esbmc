#include <c2gil/c_language.h>
#include <c2gil/clang_options.h>
#include <goto2gil/facts.h>
#include <goto2gil/goto2gil.h>
#include <goto2gil/print.h>
#include <goto2gil/runtime.h>
#include <goto-programs/goto_convert_functions.h>
#include <langapi/language_ui.h>
#include <langapi/mode.h>
#include <util/base/filesystem.h>
#include <util/base/signal_catcher.h>
#include <util/config/cmdline.h>
#include <util/config/config.h>
#include <util/config/parseoptions.h>

#include <boost/filesystem.hpp>

#include <algorithm>
#include <csignal>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>

namespace
{
// The program has no translation, and it is this compiler's fault. The front
// end ends so too: what it does not expect, it answers with abort().
const char internal_error[] =
  "c2gil: internal error, there is no translation\n";
constexpr int internal_error_status = 70; // EX_SOFTWARE of sysexits.h

// There is a translation, but some functions of it only fail.
constexpr int refused_functions_status = 2;

void end_after_signal(int)
{
  signal_safe_write(2, internal_error, std::strlen(internal_error));
  file_operations::remove_registered_tmps_from_signal();
  std::_Exit(internal_error_status);
}

using stringst = std::vector<std::string>;

const struct group_opt_templ c2gil_options[] = {
  {"Basic Usage",
   {{"input-file",
     boost::program_options::value<stringst>()->value_name("file.c"),
     "the program, one C file"}}},
  {"Options",
   {{"output,o",
     boost::program_options::value<std::string>()->value_name("file.gil"),
     "where to write the translation (default: standard output)"},
    {"include,I",
     boost::program_options::value<stringst>()->value_name("path"),
     "set include path"},
    {"include-file",
     boost::program_options::value<stringst>()->value_name("file"),
     "include a file before the program"},
    {"define,D",
     boost::program_options::value<stringst>()->value_name("macro"),
     "define preprocessor macro"},
    {"warning,W",
     boost::program_options::value<stringst>()->value_name("option"),
     "pass a warning option to clang, or any other as c,<option>"},
    {c2gil_languaget::all_functions,
     NULL,
     "translate every function of the file, not only what main() reaches, for "
     "proofs of one function at a time: no main() is needed, nothing sets the "
     "global variables, and a function without a translation becomes a "
     "procedure that fails (status 2)"},
    {"facts",
     boost::program_options::value<std::string>()->value_name("file.json"),
     "where to write what a specification needs to know to name a part of the "
     "program: its structures, functions, global variables and string "
     "literals"},
    {"show-goto", NULL, "print the GOTO program and stop"},
    {"list-runtime",
     NULL,
     "print the runtime's procedures that a translation can call, each with "
     "its number of arguments, and stop"}}},
  {"end", {{"", NULL, "end of options"}}},
  {"Hidden Options", {{"", NULL, ""}}}};

class c2gil_parseopt : public parseoptions_baset, public language_uit
{
public:
  c2gil_parseopt(int argc, const char **argv)
    : parseoptions_baset(c2gil_options, argc, argv)
  {
  }

  int doit() override
  {
#ifndef _WIN32
    for (int signal : {SIGABRT, SIGSEGV, SIGBUS, SIGFPE, SIGILL})
      install_altstack_handler(signal, end_after_signal, false);
#endif
    try
    {
      return run();
    }
    catch (const std::exception &e)
    {
      std::cerr << e.what() << "\n";
    }
    catch (...)
    {
      // the front end also throws numbers and texts
    }
    std::cerr << internal_error;
    return internal_error_status;
  }

private:
  int run()
  {
    if (cmdline.isset("list-runtime"))
    {
      list_runtime();
      return 0;
    }
    if (cmdline.args.size() != 1)
    {
      log_error("c2gil translates one C file");
      return 1;
    }

    auto prelude = file_operations::create_tmp_file("c2gil.%%%%-%%%%.h");
    const std::string &text = runtime::prelude();
    if (
      !prelude.file() ||
      std::fwrite(text.data(), 1, text.size(), prelude.file()) != text.size() ||
      std::fflush(prelude.file()))
    {
      log_error("cannot write a temporary file");
      return 1;
    }
    set_front_end_options(prelude.path());

    if (config.set(cmdline))
      return 1;
    config.options.cmdline(cmdline);
    set_sysroot();
    set_verbosity_msg(VerbosityLevel::Error);
    if (parse(cmdline) || typecheck() || final())
      return 1;

    goto_functionst functions;
    goto_convert(context, config.options, functions);
    if (cmdline.isset("show-goto"))
    {
      functions.output(ns, std::cout);
      return 0;
    }
    return translate(functions);
  }

  /// The headers of the C library are looked for beside the running program,
  /// so that an installation can be moved. Without them there, the front end
  /// takes the directory that the build was configured with.
  static void set_sysroot()
  {
    boost::system::error_code error;
    const boost::filesystem::path program =
      boost::filesystem::read_symlink("/proc/self/exe", error);
    if (error)
      return;
    const boost::filesystem::path sysroot =
      program.parent_path().parent_path() / "share" / "c2gil" / "sysroot";
    if (boost::filesystem::is_directory(sysroot, error))
      config.options.set_option("sysroot", sysroot.string());
  }

  static void list_runtime()
  {
    stringst lines;
    for (const runtime_proct &proc : runtime::all())
      lines.push_back(
        std::string(proc.name) + " " + std::to_string(proc.arguments));
    std::sort(lines.begin(), lines.end());
    lines.erase(std::unique(lines.begin(), lines.end()), lines.end());
    for (const std::string &line : lines)
      std::cout << line << "\n";
  }

  /// Sets what every translation needs, as if it had been given on the command
  /// line, in front of what was.
  void set_front_end_options(const std::string &prelude)
  {
    cmdline.set("cheri", std::string("purecap"), {"purecap"});
    cmdline.set("no-library", std::string(), {});

    std::string clang = "c";
    for (const std::string &option : clang_options())
      clang += "," + option;
    prepend("warning", clang);
    prepend("include-file", prelude);
  }

  void prepend(const char *option, const std::string &value)
  {
    std::list<std::string> values = {value};
    if (cmdline.isset(option))
      for (const std::string &given : cmdline.get_values(option))
        values.push_back(given);
    cmdline.set(option, stringst(values.begin(), values.end()), values);
  }

  static bool write(const std::string &path, const std::string &text)
  {
    std::ofstream out(path, std::ios::binary);
    out << text;
    out.close();
    if (!out)
      log_error("cannot write {}", path);
    return !!out;
  }

  int translate(const goto_functionst &functions)
  {
    std::string text, facts_file;
    std::vector<refusalt> refused;
    try
    {
      const auto &language =
        static_cast<const c2gil_languaget &>(*langmap.at(language_idt::C));
      const front_end_factst facts = language.facts(context);
      const goto2gilt translation(ns, functions);
      const translationt translated =
        cmdline.isset(c2gil_languaget::all_functions)
          ? translation.translate_all(facts)
          : translation.translate(facts);
      text = gil::print(translated.program);
      refused = translated.refused;
      if (cmdline.isset("facts"))
        facts_file = facts_text(translated, facts, ns);
    }
    catch (const goto2gil_unsupported &e)
    {
      std::cerr << e.what() << "\n";
      return 1;
    }

    if (!cmdline.isset("output"))
      std::cout << text << std::flush;
    else if (!write(cmdline.getval("output"), text))
      return 1;
    if (cmdline.isset("facts") && !write(cmdline.getval("facts"), facts_file))
      return 1;
    if (refused.empty())
      return 0;
    std::cerr << ::text(refused) << "\n";
    return refused_functions_status;
  }
};
} // namespace

int main(int argc, const char **argv)
{
  // A configuration file of ESBMC's has options that this program does not.
  char env[] = "ESBMC_CONFIG_FILE=";
  putenv(env);
  c2gil_parseopt parseopt(argc, argv);
  return parseopt.main();
}

const mode_table_et mode_table[] = {
  {language_idt::C, &new_c2gil_language},
  LANGAPI_MODE_END};
