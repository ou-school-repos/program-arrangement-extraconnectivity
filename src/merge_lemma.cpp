// Checks for docs/all-k-telescoping.md (slice-merging proof, every K).
// Mode "gain N": sigma_k(a) + sigma_k(b) - sigma_k(a+b) >= ceil(sigma_k(b)/k)
//   for 1 <= b <= a, a + b <= N, k = 1..5.
// Mode "box d1 d2 ...": every nonempty subset of the box; mode "rand K n seed":
//   n random sets in Z^K (perturbed boxes, sparse sets, nested slice stacks).
// For each set and each coordinate q with b_q >= 2 slices, checks
//   (M1) b_q P_q < 2R + delta_q P_q,
//   (M2) L_q < R if delta_q = 0, else L_q < R + beta (E + (K-2) delta_q),
//        beta = max_{c != q} b_c,
//   (M3) if delta_q = 0 for every q with b_q >= 2, some such q has L_q <= drop_q,
//   (M4) delta_q = 0 and a slice > R/2 force b_q = 2; and if also every b_c <= 2,
//        no slice exceeds 2^(d-1), d = ceil(log2 R),
// and reports the largest min_q (L_q - drop_q) / (delta_q E) over the sets.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <random>
#include <set>
#include <string>
#include <vector>
typedef long long ll;
typedef std::vector<int> Pt;
static std::vector<std::vector<ll>> sg; // sg[k][m]
static ll ipw(ll b, int e) {
    ll r = 1;
    while (e-- > 0)
        r *= b;
    return r;
}
static void build(int K, int N) {
    sg.assign(static_cast<size_t>(K) + 1, std::vector<ll>(static_cast<size_t>(N) + 1, 0));
    for (int k = 1; k <= K; ++k) {
        ll s = 1, box = 1, u = k; // box (s+1)^i s^(k-i), projections u
        int i = 0;
        for (int m = 1; m <= N; ++m) {
            while (m >= box * (s + 1) / s) {
                box = box * (s + 1) / s;
                if (++i == k) {
                    i = 0;
                    ++s;
                }
                u = (k - i) * ipw(s + 1, i) * ipw(s, k - i - 1);
                if (i > 0)
                    u += i * ipw(s + 1, i - 1) * ipw(s, k - i);
            }
            sg[k][m] = u + (m > box ? (k == 1 ? 0 : sg[k - 1][m - box]) : 0);
        }
    }
}
static ll CL(ll a) {
    ll d = 0;
    while ((1LL << d) < a)
        ++d;
    return a * d;
}
struct Stat {
    ll sets = 0, f1 = 0, f2 = 0, f3 = 0, f4 = 0, e0 = 0;
    double worst = -1e18;
    ll worstR = 0;
} st;
static Pt drop(const Pt &v, int c) {
    Pt w = v;
    w.erase(w.begin() + c);
    return w;
}
static void check(const std::vector<Pt> &S, int K) {
    const ll R = static_cast<ll>(S.size());
    if (R < 2)
        return;
    ++st.sets;
    std::vector<ll> P(K), b(K), dl(K), L(K), dr(K);
    std::vector<std::map<int, std::vector<Pt>>> sl(K);
    std::vector<std::vector<Pt>> proj(K);
    ll U = 0;
    for (int c = 0; c < K; ++c) {
        for (const Pt &v : S)
            sl[c][v[c]].push_back(drop(v, c));
        std::set<Pt> p;
        for (const Pt &v : S)
            p.insert(drop(v, c));
        proj[c].assign(p.begin(), p.end());
        P[c] = static_cast<ll>(p.size());
        b[c] = static_cast<ll>(sl[c].size());
        U += P[c];
    }
    const ll E = U - sg[K][R];
    bool anyOK = false, rigid = true, cube = true;
    ll half = 1; // 2^(d-1)
    while (2 * half < R)
        half *= 2;
    for (int c = 0; c < K; ++c)
        cube = cube && b[c] <= 2;
    double best = 1e18;
    for (int q = 0; q < K; ++q) {
        dl[q] = P[q] - sg[K][R];
        dr[q] = CL(R);
        ll top = 0;
        L[q] = 0;
        for (auto &kv : sl[q]) {
            const ll a = static_cast<ll>(kv.second.size());
            dl[q] += sg[K - 1][a];
            dr[q] -= CL(a);
            top = std::max(top, a);
            std::set<Pt> in(kv.second.begin(), kv.second.end());
            std::set<std::pair<int, Pt>> lines;
            for (const Pt &z : kv.second)
                for (int c = 0; c < K - 1; ++c)
                    lines.insert({c, drop(z, c)});
            for (const Pt &y : proj[q]) {
                if (in.count(y))
                    continue;
                for (int c = 0; c < K - 1; ++c)
                    if (lines.count({c, drop(y, c)})) {
                        ++L[q];
                        break;
                    }
            }
        }
        if (dl[q] < 0 || dl[q] > E)
            ++st.f1;
        if (b[q] < 2)
            continue;
        rigid = rigid && dl[q] == 0;
        if (dl[q] == 0 && ((2 * top > R && b[q] != 2) || (cube && top > half)))
            ++st.f4;
        if (b[q] * P[q] >= 2 * R + dl[q] * P[q])
            ++st.f1;
        ll beta = 0;
        for (int c = 0; c < K; ++c)
            if (c != q)
                beta = std::max(beta, b[c]);
        const ll rhs = dl[q] == 0 ? R : R + beta * (E + (K - 2) * dl[q]);
        if (L[q] >= rhs)
            ++st.f2;
        if (L[q] <= dr[q]) {
            anyOK = true;
            best = std::min(best, 0.0);
        } else if (dl[q] > 0)
            best = std::min(best, static_cast<double>(L[q] - dr[q]) /
                                      static_cast<double>(dl[q] * E));
    }
    if (rigid) {
        ++st.e0;
        if (!anyOK)
            ++st.f3;
    }
    if (best > st.worst) {
        st.worst = best;
        st.worstR = R;
    }
}
int main(int argc, char **argv) {
    const std::string mode = argc > 1 ? argv[1] : "gain";
    if (mode == "gain") {
        const int N = argc > 2 ? atoi(argv[2]) : 3000;
        build(5, N);
        for (int k = 1; k <= 5; ++k) {
            ll fail = 0, tight = 0;
            for (int a = 1; a <= N; ++a)
                for (int c = 1; c <= a && a + c <= N; ++c) {
                    const ll g = sg[k][a] + sg[k][c] - sg[k][a + c];
                    const ll need = (sg[k][c] + k - 1) / k;
                    fail += g < need;
                    tight += g == need;
                }
            printf("gain k=%d N=%d: %lld failures, %lld ties\n", k, N, fail, tight);
        }
        return 0;
    }
    if (mode == "box") {
        const int K = argc - 2;
        std::vector<int> d(K);
        int V = 1;
        for (int c = 0; c < K; ++c)
            V *= d[c] = atoi(argv[2 + c]);
        build(K, V + 1);
        std::vector<Pt> all;
        for (int x = 0; x < V; ++x) {
            Pt p(K);
            int y = x;
            for (int c = 0; c < K; ++c) {
                p[c] = y % d[c];
                y /= d[c];
            }
            all.push_back(p);
        }
        for (ll m = 1; m < (1LL << V); ++m) {
            std::vector<Pt> S;
            for (int x = 0; x < V; ++x)
                if (m >> x & 1)
                    S.push_back(all[x]);
            check(S, K);
        }
    } else {
        const int K = atoi(argv[2]), n = atoi(argv[3]);
        std::mt19937 g(static_cast<unsigned>(atoi(argv[4])));
        build(K, 20000);
        for (int it = 0; it < n; ++it) {
            std::set<Pt> S;
            const int side = 1 + static_cast<int>(g() % (K == 3 ? 6 : K == 4 ? 4 : 3));
            Pt dim(K);
            for (int c = 0; c < K; ++c)
                dim[c] = std::max(1, side + static_cast<int>(g() % 3) - 1);
            const int keep = g() % 3 == 0 ? static_cast<int>(g() % 100) : 100;
            Pt p(K, 0);
            for (;;) {
                if (static_cast<int>(g() % 100) < keep)
                    S.insert(p);
                int c = 0;
                while (c < K && ++p[c] == dim[c])
                    p[c++] = 0;
                if (c == K)
                    break;
            }
            // extra points: attached to a line of S, on one long line, or far away
            const int extra = static_cast<int>(g() % 12), kind = static_cast<int>(g() % 3);
            const int c0 = static_cast<int>(g() % K);
            for (int e = 0; e < extra; ++e) {
                Pt v(K);
                for (int c = 0; c < K; ++c)
                    v[c] = static_cast<int>(g() % dim[c]);
                if (kind == 0)
                    v[g() % K] = side + 2 + static_cast<int>(g() % 3);
                else if (kind == 1) {
                    std::fill(v.begin(), v.end(), 0);
                    v[c0] = side + 2 + e;
                } else
                    for (int c = 0; c < K; ++c)
                        v[c] = 20 + static_cast<int>(g() % 30);
                S.insert(v);
            }
            check(std::vector<Pt>(S.begin(), S.end()), K);
        }
    }
    printf("sets %lld (rigid: %lld): failures M1 %lld, M2 %lld, M3 %lld, M4 %lld; "
           "max min_q (L-drop)+/(delta E) = %.4f at R=%lld\n",
           st.sets, st.e0, st.f1, st.f2, st.f3, st.f4, st.worst, st.worstR);
    return 0;
}
