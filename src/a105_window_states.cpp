// How far does plain slice recursion get on Phi_{10,5}(r) >= 298, 26<=r<=60?
//
// A state is a sorted slice shape (a partition of r into at most 10 parts) and
// a pool size P with max part <= P <= r.  The bound is `plainBound 9 4 r P`
// from PlainRecursionResearch.lean.  Three inputs phi <= Phi_{9,4}:
//   CERT    proved table (`phi94ext`, volumes 1..26; 0 above)
//   CASC    CERT plus 107 for volumes >= 22 (implied by `a94_cascade_data`;
//           not yet stated as a profile lemma)
//   SEARCH  CERT plus local-search values on 27..59.  These are UPPER bounds on
//           Phi_{9,4}, so this column is the most plain recursion could do.
//
// Result (2026-12-16): CERT reproduces the 461 open states at r = 26.  CASC
// closes 52..60.  SEARCH closes 33..60, so 26..32 need more than plain
// recursion, and 33..51 need better proved bounds on A(9,4) up to volume 40.
//
// Build: g++ -O3 -std=c++17 -o a105_window_states src/a105_window_states.cpp
#include <algorithm>
#include <array>
#include <cstdio>
#include <vector>

static const int CERT[27] = {0,   20,  34,  47,  56,  67,  76,  84,  88,
                             95,  102, 109, 116, 123, 126, 129, 128, 135,
                             141, 143, 145, 144, 152, 157, 162, 163, 168};
// `hb_conjecture_check anneal 9 4 22 59 200000 1`, volumes 27..59
static const int SEARCH[33] = {193, 196, 203, 206, 209, 208, 218, 224, 231,
                               234, 241, 244, 247, 246, 254, 258, 267, 272,
                               278, 281, 284, 283, 290, 294, 301, 296, 307,
                               306, 314, 318, 326, 328, 331};

struct Run {
    int r = 0;
    std::array<int, 61> phi{};
    long long states = 0, open = 0;
    int maxOpenP = 0;
    std::vector<int> a;

    void check() {
        const int lo = a[0]; // parts are non-increasing
        for (int P = lo; P <= r; P++) {
            states++;
            // each of the 10 - |a| empty slices absorbs P incidences
            long long bound = 6LL * P - r,
                      useful = (long long)(10 - a.size()) * P;
            if (bound >= 298)
                continue;
            for (int x : a) {
                const int f = phi[x];
                const int base = std::max(0, f + x - P);
                bound += base;
                useful += std::min(P - x, std::max(0, P + base - f - x));
            }
            bound += std::max(0LL, 4LL * P - useful);
            if (bound < 298)
                open++, maxOpenP = std::max(maxOpenP, P);
        }
    }
    void parts(int left, int cap) {
        if (!left) {
            check();
            return;
        }
        if ((int)a.size() == 10)
            return;
        for (int x = std::min(left, cap); x >= 1; x--) {
            if (x * (10 - (int)a.size()) < left)
                break;
            a.push_back(x);
            parts(left - x, x);
            a.pop_back();
        }
    }
};

int main() {
    printf(
        "  r |       CERT open maxP |       CASC open maxP |     SEARCH open "
        "maxP\n");
    for (int r = 26; r <= 60; r++) {
        printf("%3d", r);
        for (int mode = 0; mode < 3; mode++) {
            Run run;
            run.r = r;
            run.phi.fill(0);
            for (int v = 1; v <= 60; v++) {
                if (v <= 26)
                    run.phi[v] = CERT[v];
                if (mode == 1 && v >= 22)
                    run.phi[v] = std::max(run.phi[v], 107);
                if (mode == 2 && v >= 27)
                    run.phi[v] = SEARCH[std::min(v, 59) - 27];
            }
            run.parts(r, r);
            printf(" | %14lld %4d", run.open, run.maxOpenP);
        }
        printf("\n");
        fflush(stdout);
    }
}
