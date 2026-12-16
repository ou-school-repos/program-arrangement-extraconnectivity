// How far does plain slice recursion get on Phi_{10,5}(r) >= 298, 26<=r<=60?
//
// A state is a sorted slice shape (a partition of r into at most 10 parts) and
// a pool size P with max part <= P <= r.  The bound is `plainBound 9 4 r P`
// from PlainRecursionResearch.lean.  Three inputs phi <= Phi_{9,4}:
//   CERT    proved table (`phi94ext`, volumes 1..26; 0 above)
//   CASC    CERT plus the proved `boundary_profile_A94_ge_107_of_range` for
//           volumes 22..60
//   SEARCH  CERT plus local-search values on 27..59.  These are UPPER bounds on
//           Phi_{9,4}, so this column is the most plain recursion could do.
//
// Result (2026-12-16): CERT reproduces the 461 open states at r = 26.  CASC
// closes 52..60.  SEARCH and FLAT170 close 33..60.  UPPER still leaves states
// open on 26..30 (so those need more than plain recursion) and closes 31..32.
//
//   UPPER   search upper bounds at every volume: states open here cannot be
//           closed by ANY improvement of the Phi_{9,4} table.
//   FLAT170 CASC plus a HYPOTHETICAL 170 on 27..60 (not proved).
// Run with any argument to compute the bottom-up chain phi72 -> phi83 -> phi94.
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

// `hb_conjecture_check anneal 9 4 1 26 300000 1`, volumes 1..26: UPPER bounds
static const int SEARCHLOW[27] = {0,   20,  34,  47,  56,  68,  76,  84,  88,
                                  99,  106, 113, 116, 123, 126, 129, 128, 139,
                                  146, 153, 156, 163, 166, 169, 168, 179, 186};

struct Run {
    int r = 0;
    std::array<int, 61> phi{};
    long long states = 0, open = 0;
    int maxOpenP = 0, maxSlice = 0;
    long long minBound = 1LL << 60;
    std::vector<int> a;

    void check() {
        const int lo = a[0]; // parts are non-increasing
        for (int P = lo; P <= r; P++) {
            states++;
            // each of the 10 - |a| empty slices absorbs P incidences
            long long bound = 6LL * P - r,
                      useful = (long long)(10 - a.size()) * P;
            for (int x : a) {
                const int f = phi[x];
                const int base = std::max(0, f + x - P);
                bound += base;
                useful += std::min(P - x, std::max(0, P + base - f - x));
            }
            bound += std::max(0LL, 4LL * P - useful);
            minBound = std::min(minBound, bound);
            if (bound < 298)
                open++, maxOpenP = std::max(maxOpenP, P),
                        maxSlice = std::max(maxSlice, a[0]);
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

// Exact-over-states plain recursion A(n-1, k-1) -> A(n, k), volume R, with
// n = N + 1: the bottom-up chain phi72 -> phi83 -> phi94.
static long long plain(int N, int K, int R, const std::vector<int> &phi) {
    long long best = 1LL << 60;
    std::vector<int> a;
    auto go = [&](auto &&self, int left, int cap) -> void {
        if (!left) {
            for (int P = a[0]; P <= R; P++) {
                long long bound = (long long)(N + 1 - K) * P - R,
                          useful = (long long)(N + 1 - a.size()) * P;
                for (int x : a) {
                    const int f = phi[x], base = std::max(0, f + x - P);
                    bound += base;
                    useful += std::min(P - x, std::max(0, P + base - f - x));
                }
                bound += std::max(0LL, (long long)K * P - useful);
                best = std::min(best, bound);
            }
            return;
        }
        if ((int)a.size() == N + 1)
            return;
        for (int x = std::min(left, cap); x >= 1; x--) {
            if (x * (N + 1 - (int)a.size()) < left)
                break;
            a.push_back(x);
            self(self, left - x, x);
            a.pop_back();
        }
    };
    go(go, R, R);
    return best;
}

int main(int argc, char **) {
    if (argc > 1) { // any argument: run the bottom-up chain instead
        // phi72: the certified table (A94StateUniquenessResearch.lean), 1..16
        std::vector<int> f72 = {0,  10, 14, 17, 16, 19, 18, 20, 19,
                                18, 20, 19, 18, 19, 18, 17, 16};
        f72.resize(61, 0);
        std::vector<int> f83(61, 0), f94(61, 0);
        for (int R = 1; R <= 60; R++) {
            f83[R] = static_cast<int>(plain(7, 2, R, f72));
            printf("phi83 %d %d\n", R, f83[R]);
            fflush(stdout);
        }
        for (int R = 1; R <= 60; R++) {
            f94[R] = static_cast<int>(plain(8, 3, R, f83));
            printf("phi94 %d %d\n", R, f94[R]);
            fflush(stdout);
        }
        for (int r = 26; r <= 60; r++) {
            Run run;
            run.r = r;
            run.phi.fill(0);
            for (int v = 1; v <= 60; v++)
                run.phi[v] = std::max(f94[v], v <= 26 ? CERT[v] : 107);
            run.parts(r, r);
            printf("win %d open=%lld maxslice=%d min=%lld\n", r, run.open,
                   run.maxSlice, run.minBound);
            fflush(stdout);
        }
        return 0;
    }
    printf("columns: open states, max P, max slice among open, min bound\n");
    for (int r = 26; r <= 60; r++) {
        printf("%3d", r);
        for (int mode = 0; mode < 5; mode++) { // CERT CASC SEARCH FLAT170 UPPER
            Run run;
            run.r = r;
            run.phi.fill(0);
            for (int v = 1; v <= 60; v++) {
                if (v <= 26)
                    run.phi[v] = CERT[v];
                if ((mode == 1 || mode == 3) && v >= 22)
                    run.phi[v] = std::max(run.phi[v], 107);
                if (mode == 2 && v >= 27)
                    run.phi[v] = SEARCH[std::min(v, 59) - 27];
                if (mode == 3 && v >= 27)
                    run.phi[v] = 170;
            }
            if (mode == 4) // the most any lower-bound table could be
                for (int v = 1; v <= 60; v++)
                    run.phi[v] =
                        v <= 26 ? SEARCHLOW[v] : SEARCH[std::min(v, 59) - 27];
            run.parts(r, r);
            printf(" | %6lld %2d %2d %4lld", run.open, run.maxOpenP,
                   run.maxSlice, run.minBound);
        }
        printf("\n");
        fflush(stdout);
    }
}
