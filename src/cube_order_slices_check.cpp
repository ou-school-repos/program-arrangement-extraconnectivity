// For prefixes I_K(R) of the cube order, slice along coordinate p and test:
//  (a) each slice (with coordinate p dropped) is exactly a prefix of the
//  (K-1)-dim cube order; (b) slice sizes are non-increasing in the slice value
//  c; (c) going R -> R+1 grows exactly one slice by one point.
// Build: g++ -O2 -std=c++17 -o cube_order_slices_check
// src/cube_order_slices_check.cpp Usage: ./cube_order_slices_check KMAX RMAX
// SMAX
#include <bits/stdc++.h>
using namespace std;
typedef vector<int> P;
bool prec(const P &x, const P &y) {
    int K = x.size();
    if (K == 1)
        return x[0] < y[0];
    int sx = *max_element(x.begin(), x.end()),
        sy = *max_element(y.begin(), y.end());
    if (sx != sy)
        return sx < sy;
    int ix = 0, it = 0;
    for (int p = 0; p < K; p++) {
        if (x[p] == sx)
            ix = p;
        if (y[p] == sy)
            it = p;
    }
    if (ix != it)
        return ix < it;
    P dx, dy;
    for (int p = 0; p < K; p++)
        if (p != ix) {
            dx.push_back(x[p]);
            dy.push_back(y[p]);
        }
    return prec(dx, dy);
}
vector<P> allPts(int K, int SM) {
    vector<P> pts;
    P x(K, 0);
    function<void(int)> gen = [&](int p) {
        if (p == K) {
            pts.push_back(x);
            return;
        }
        for (int v = 0; v <= SM; v++) {
            x[p] = v;
            gen(p + 1);
        }
    };
    gen(0);
    sort(pts.begin(), pts.end(), prec);
    return pts;
}
int main(int argc, char **argv) {
    if (argc != 4 || atoi(argv[1]) < 2 || atoi(argv[2]) < 1 ||
        atoi(argv[3]) < 0) {
        fprintf(stderr,
                "usage: %s KMAX RMAX SMAX (KMAX>=2, RMAX>=1, SMAX>=0)\n",
                argv[0]);
        return 2;
    }
    int KM = atoi(argv[1]), RM = atoi(argv[2]), SM = atoi(argv[3]);
    for (int K = 2; K <= KM; K++) {
        auto pts = allPts(K, SM), low = allPts(K - 1, SM);
        if ((int)pts.size() < RM) {
            fprintf(stderr, "SMAX too small: (SMAX+1)^%d < RMAX=%d\n", K, RM);
            return 2;
        }
        for (int p = 0; p < K; p++) {
            long fa = 0, fb = 0, fc = 0;
            vector<int> prevSizes;
            for (int R = 1; R <= RM && R <= (int)pts.size(); R++) {
                map<int, set<P>> sl;
                for (int t = 0; t < R; t++) {
                    P d;
                    for (int q = 0; q < K; q++)
                        if (q != p)
                            d.push_back(pts[t][q]);
                    sl[pts[t][p]].insert(d);
                }
                vector<int> sizes;
                int prevc = -1, cc = 0;
                for (auto &kv : sl) {
                    if (kv.first != prevc + 1) {
                        fb++;
                    } // gap in slice values
                    prevc = kv.first;
                    sizes.push_back(kv.second.size());
                    set<P> pre(low.begin(), low.begin() + kv.second.size());
                    if (pre != kv.second)
                        fa++;
                    cc++;
                }
                for (size_t j = 1; j < sizes.size(); j++)
                    if (sizes[j] > sizes[j - 1])
                        fb++;
                if (R > 1) {
                    int diff = 0, tot = 0;
                    size_t L = max(sizes.size(), prevSizes.size());
                    for (size_t j = 0; j < L; j++) {
                        int a = j < sizes.size() ? sizes[j] : 0,
                            b = j < prevSizes.size() ? prevSizes[j] : 0;
                        tot += abs(a - b);
                        if (a != b)
                            diff++;
                    }
                    if (!(diff == 1 && tot == 1))
                        fc++;
                }
                prevSizes = sizes;
            }
            printf("K=%d coord p=%d: (a) slice-not-prefix %ld, (b) order "
                   "violations %ld, (c) single-growth violations %ld\n",
                   K, p, fa, fb, fc);
        }
    }
}
