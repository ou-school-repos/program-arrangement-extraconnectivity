// Explore Lev-Rudnev Section 5 on slab lists (arithmetic form).
// Dimension N sets, slabs are (N-1)-dim initial segments with sizes
// m_0>=m_1>=...  Objective
//   Phi(L) = max L + sum sigma_{N-1}(m_z)  (claim, Thm 2.4:  sigma_N(sum L) <=
//   Phi(L)).
// Moves (valid by Lemma 2.3 in dim N-1): for non-max slabs x<=y (positions
// >=1), delta=min(dstar(x),gap(y)), replace (x,y) by (x-delta,y+delta) provided
// y+delta <= max. We check Phi never increases, then print the normal forms (no
// valid move) reached from every partition, to see what the final inequality
// must cover. Build: g++ -O2 -std=c++17 -o slab_normal_form
// src/slab_normal_form.cpp Usage: ./slab_normal_form N RMAX [verbose]
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
vector<vector<ll>> sg;
ll ipow(ll b, int e) {
    ll r = 1;
    while (e-- > 0)
        r *= b;
    return r;
}
ll boxSigma(int n, ll K, int i) {
    ll s = 0;
    if (i > 0)
        s += (ll)i * ipow(K + 1, i - 1) * ipow(K, n - i);
    s += (ll)(n - i) * ipow(K + 1, i) * ipow(K, n - i - 1);
    return s;
}
void decomp(int n, ll m, ll &K, int &i, ll &M) {
    for (K = 1;; K++)
        if (ipow(K, n) > m) {
            K--;
            break;
        }
    for (i = 0; i < n; i++)
        if (m < ipow(K + 1, i + 1) * ipow(K, n - i - 1)) {
            M = ipow(K + 1, i) * ipow(K, n - i);
            return;
        }
}
vector<vector<ll>> chainv; // chainv[n] = sorted closed sizes
ll ip(int n, ll m) {
    if (m <= 1)
        return 0;
    auto it = lower_bound(chainv[n].begin(), chainv[n].end(), m);
    return it == chainv[n].begin() ? 0 : *(it - 1);
}
ll clstar(int n, ll m) {
    auto it = find_if(chainv[n].begin(), chainv[n].end(),
                      [m](ll c) { return c > m; });
    return it == chainv[n].end() ? -1 : *it;
}
int NN;
ll Phi(const vector<ll> &L) {
    ll mx = 0, s = 0;
    for (ll x : L) {
        mx = max(mx, x);
        s += sg[NN - 1][x];
    }
    return mx + s;
}
int main(int argc, char **argv) {
    int N = atoi(argv[1]), RM = atoi(argv[2]);
    bool verbose = argc > 3;
    NN = N;
    sg.assign(N + 1, vector<ll>(RM + 2, 0));
    for (int m = 1; m <= RM + 1; m++)
        sg[1][m] = 1;
    for (int n = 2; n <= N; n++)
        for (int m = 1; m <= RM + 1; m++) {
            ll K;
            int i;
            ll M;
            decomp(n, m, K, i, M);
            sg[n][m] = boxSigma(n, K, i) + sg[n - 1][m - M];
        }
    chainv.assign(N + 1, {});
    for (int n = 1; n <= N; n++) {
        set<ll> cs;
        for (ll K = 1; K <= RM + 2; K++)
            for (int i = 0; i < n; i++) {
                ll v = ipow(K + 1, i) * ipow(K, n - i);
                if (v <= 4 * (RM + 2))
                    cs.insert(v);
            }
        chainv[n] = vector<ll>(cs.begin(), cs.end());
    }
    long incr = 0, total = 0, nfBad = 0;
    for (int R = 2; R <= RM; R++) {
        // enumerate partitions
        vector<ll> cur;
        vector<vector<ll>> parts;
        function<void(ll, ll)> gen = [&](ll rem, ll cap) {
            if (rem == 0) {
                parts.push_back(cur);
                return;
            }
            for (ll x = min(rem, cap); x >= 1; x--) {
                cur.push_back(x);
                gen(rem - x, x);
                cur.pop_back();
            }
        };
        gen(R, R);
        for (auto L : parts) {
            total++;
            bool moved = true;
            while (moved) {
                moved = false;
                sort(L.rbegin(), L.rend());
                ll mx = L[0];
                for (size_t a = 1; a < L.size() && !moved; a++)
                    for (size_t b = 1; b < L.size() && !moved; b++) {
                        if (a == b || L[a] > L[b])
                            continue; // x=L[a] <= y=L[b]
                        ll x = L[a], y = L[b];
                        ll ds = x - ip(N - 1, x), gp = clstar(N - 1, y) - y;
                        ll d = min(ds, gp);
                        if (d < 1 || y + d > mx)
                            continue;
                        vector<ll> M2 = L;
                        M2[a] = x - d;
                        M2[b] = y + d;
                        if (M2[a] == 0)
                            M2.erase(M2.begin() + a);
                        ll before = Phi(L), after = Phi(M2);
                        if (after > before) {
                            incr++;
                        }
                        L = M2;
                        moved = true;
                    }
            }
            sort(L.rbegin(), L.rend());
            string key;
            for (ll x : L)
                key += to_string(x) + " ";
            ll ph = Phi(L), sN = sg[N][R];
            if (ph < sN)
                nfBad++;
            if (verbose && R <= 18)
                printf("R=%d NF: %s Phi=%lld sigma=%lld\n", R, key.c_str(), ph,
                       sN);
        }
    }
    printf("N=%d R<=%d: partitions=%ld, move-increases=%ld, normal-form "
           "violations of Thm2.4=%ld\n",
           N, RM, total, incr, nfBad);
}
