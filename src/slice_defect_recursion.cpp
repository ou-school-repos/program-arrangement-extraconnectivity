// Slice recursion for the maximum defect F_K(R) = max (R*K - sum_unique_roots):
//   F_1(R) = R-1 (R>=1),  F_K(R) = max over a_1>=a_2>=..>=1, sum a_i = R of
//   sum F_{K-1}(a_i) + R - a_1,   F_K(0)=0.
// DP over (remaining, cap).  Compare against Umin from
// src/min_unique_roots.cpp:
//   F_K(R) = R*K - Umin(R).   Build: g++ -O2 -std=c++17 -o
//   slice_defect_recursion ...
// Usage: ./slice_defect_recursion KMAX RMAX   (prints F_K(R) and E_seq(R))
#include <bits/stdc++.h>
using namespace std;
int main(int argc, char **argv) {
    if (argc != 3 || atoi(argv[1]) < 1 || atoi(argv[2]) < 0) {
        fprintf(stderr, "usage: %s KMAX RMAX (KMAX>=1, RMAX>=0)\n", argv[0]);
        return 2;
    }
    int KM = atoi(argv[1]), RM = atoi(argv[2]);
    vector<vector<long>> F(KM + 1, vector<long>(RM + 1, 0));
    for (int R = 1; R <= RM; R++)
        F[1][R] = R - 1;
    for (int K = 2; K <= KM; K++) {
        for (int R = 1; R <= RM; R++) {
            // G[m][c]: best sum F_{K-1}(a_i) over partitions of m with parts <=
            // c answer = max over a1 of F[K-1][a1] + G[R-a1][a1] + R - a1
            vector<vector<long>> G(R + 1, vector<long>(R + 1, LONG_MIN));
            for (int c = 0; c <= R; c++)
                G[0][c] = 0;
            for (int m = 1; m <= R; m++)
                for (int c = 1; c <= R; c++) {
                    long best = G[m][c - 1];
                    if (c <= m && G[m - c][c] != LONG_MIN)
                        best = max(best, F[K - 1][c] + G[m - c][c]);
                    G[m][c] = best;
                }
            long best = LONG_MIN;
            for (int a1 = 1; a1 <= R; a1++)
                if (G[R - a1][a1] != LONG_MIN)
                    best = max(best, F[K - 1][a1] + G[R - a1][a1] + R - a1);
            F[K][R] = best;
        }
    }
    auto E = [](int R) {
        long e = 0;
        for (int j = 0; j < R; j++)
            e += __builtin_popcount(j);
        return e;
    };
    for (int K = 1; K <= KM; K++) {
        printf("K=%d:", K);
        for (int R = 1; R <= RM; R++)
            printf(" %ld", F[K][R]);
        printf("\n");
    }
    printf("E  :");
    for (int R = 1; R <= RM; R++)
        printf(" %ld", E(R));
    printf("\n");
}
