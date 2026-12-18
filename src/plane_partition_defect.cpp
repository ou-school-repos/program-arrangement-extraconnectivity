// Exact max defect F_3(R) = 3R - min sum_p |pi_p(S)| over R-sets S in A(n,3), n
// large. Reduction: injectivity is free (coordinate p value i <-> symbol 3*i+p,
// so U is the same as on the grid N^3), and compression to down-sets does not
// increase sum_p |pi_p|.  Down-sets of N^3 are plane partitions (rows =
// partitions, each row componentwise <= the previous).  For a plane partition
// with rows r_0, r_1, ...:
//   |pi_3| = number of nonzero cells = sum of row lengths,
//   |pi_1| = sum_j r_0[j],   |pi_2| = sum_i r_i[0].
// Prints F_3(R) for R=1..RMAX for comparison with slice_defect_recursion.
// Build: g++ -O2 -std=c++17 -o plane_partition_defect
// src/plane_partition_defect.cpp Usage: ./plane_partition_defect RMAX
#include "plane_partition_enumerator.hpp"
#include <bits/stdc++.h>
using namespace std;
int RMAX;
vector<long> best; // min U per size
long long nodes = 0;
int main(int argc, char **argv) {
    if (argc != 2 || (RMAX = atoi(argv[1])) < 1) {
        fprintf(stderr, "usage: %s RMAX (RMAX>=1)\n", argv[0]);
        return 2;
    }
    best.assign(RMAX + 1, LONG_MAX);
    enumerate_plane_partitions(RMAX,
                               [&](const PlanePartition &, int tot, long U) {
                                   nodes++;
                                   if (U < best[tot])
                                       best[tot] = U;
                               });
    printf("K=3:");
    for (int R = 1; R <= RMAX; R++)
        printf(" %ld", 3L * R - best[R]);
    printf("\nnodes=%lld\n", nodes);
}
