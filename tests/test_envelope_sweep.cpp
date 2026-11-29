#include <cassert>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <sys/wait.h>

namespace {

int run(const std::string &command) {
    const int status = std::system(command.c_str());
    if (status == -1 || !WIFEXITED(status))
        return -1;
    return WEXITSTATUS(status);
}

std::string read_file(const std::filesystem::path &path) {
    std::ifstream input(path);
    std::ostringstream contents;
    contents << input.rdbuf();
    return contents.str();
}

} // namespace

int main(int argc, char **argv) {
    assert(argc == 2);
    namespace fs = std::filesystem;
    const fs::path root =
        fs::temp_directory_path() / "envelope-sweep-regression";
    fs::remove_all(root);
    fs::create_directories(root);
    const fs::path complete = root / "complete.catalogue";
    const fs::path incomplete = root / "incomplete.catalogue";
    const fs::path complete_output = root / "complete.out";
    const fs::path incomplete_output = root / "incomplete.out";

    {
        std::ofstream output(complete);
        output << "D2CAT R=3 coordinate_bound=4 symbol_bound=8\n"
               << "level patterns extensions canonical_rejections duplicates\n"
               << "2 3 22 0 19\n"
               << "# active_defect X p e isomorphism_classes witness_rows\n"
               << "1 1 2 1 1 witness\n"
               << "D2CAT_COMPLETE 3 1 1\n";
    }
    {
        std::ofstream output(incomplete);
        output << "D2CAT R=3 coordinate_bound=4 symbol_bound=8\n"
               << "level patterns extensions canonical_rejections duplicates\n"
               << "2 3 22 0 19\n";
    }

    const std::string binary = argv[1];
    const std::string complete_command = binary + " " + complete.string() +
                                         " 3 2 2 > " +
                                         complete_output.string() + " 2>&1";
    const std::string incomplete_command = binary + " " + incomplete.string() +
                                           " 3 2 2 > " +
                                           incomplete_output.string() + " 2>&1";
    assert(run(complete_command) == 0);
    assert(read_file(complete_output).find("1 3 3 yes yes") !=
           std::string::npos);
    assert(run(incomplete_command) == 2);
    assert(read_file(incomplete_output).find("incomplete") !=
           std::string::npos);

    fs::remove_all(root);
    std::cout << "Envelope catalogue completeness passed.\n";
}
