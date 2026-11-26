#include "arrangement_core.hpp"

#include <algorithm>
#include <cassert>
#include <iostream>

int main() {
    const arrangement::Instance instance(4, 2);
    const auto stabilizer = arrangement::origin_stabilizer(instance);
    assert(!stabilizer.empty());

    // The first enumerated word is (0,1), whose base-4 code is 1 but whose
    // vertex index is 0. The identity automorphism must return the index.
    assert(instance.vertices.front() == std::vector<int>({0, 1}));
    assert(instance.encode(instance.vertices.front()) == 1);
    assert(instance.index.at(1) == 0);
    const auto identity = std::find_if(
        stabilizer.begin(), stabilizer.end(), [](const auto &automorphism) {
            return automorphism.coordinates == std::vector<int>({0, 1}) &&
                   automorphism.symbols == std::vector<int>({0, 1, 2, 3});
        });
    assert(identity != stabilizer.end());
    assert(identity->apply(0, instance) == 0);

    for (const auto &automorphism : stabilizer)
        for (int vertex = 0;
             vertex < static_cast<int>(instance.vertices.size()); ++vertex)
            assert(automorphism.apply(vertex, instance) >= 0 &&
                   automorphism.apply(vertex, instance) <
                       static_cast<int>(instance.vertices.size()));

    std::cout << "Arrangement automorphism indices passed.\n";
}
