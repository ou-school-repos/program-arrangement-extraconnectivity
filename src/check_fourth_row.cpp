// Exact-integer arithmetic checks for the proposed lambda_{3m+2} proof.
// This checks displayed scalar inequalities; it does NOT prove the graph
// theorem.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
using ll = long long;
static ll gz(ll m, ll q) {
    if (q <= m + 1)
        return q * (q - 1);
    if (q <= 2 * m + 1)
        return m * (m + 1) + (q - m) * (q - m - 1);
    ll t = q - 2 * m - 2;
    return 2 * m * m + 4 * m + t * t + 3 * t;
}
static ll e2(ll m, ll R) {
    ll q = R / (m + 1), t = R % (m + 1);
    ll correction = std::max(0LL, t - (m + 1 - q));
    return q * m * (m + q) + t * t + (2 * q - 1) * t - 2 * correction;
}
static ll f3(ll m, ll x) {
    const ll anchor = 3 * m + 3;
    return x <= anchor ? e2(m, x) : e2(m, anchor) + 3 * m * (x - anchor);
}
static ll Y(ll m, ll k) { return 3 * (k - 1) * m * m + (3 * k - 9) * m; }
int main(int argc, char **argv) {
    ll M = argc > 1 ? std::atoll(argv[1]) : 200, checks = 0, fail = 0;
    ll profileChecks = 0, slopeChecks = 0, scalarChecks = 0;
    auto ck = [&](bool ok, const char *tag, ll m, ll k, ll q = -1) {
        ++checks;
        if (!ok) {
            if (fail++ < 30)
                std::printf("FAIL %s m=%lld k=%lld q=%lld\n", tag, m, k, q);
        }
    };
    for (ll m = 5; m <= M; ++m) {
        // Fourth-row exact A(m+2,2) profile split: e2(a)+e2(b)+2b <= e2(R).
        for (ll R = 3 * m + 2; R <= 4 * m - 2; ++R)
            for (ll a = m + 2; a < R; ++a) {
                ++profileChecks;
                ck(e2(m, a) + e2(m, R - a) + 2 * (R - a) <= e2(m, R),
                   "profile-split", m, 3, R);
            }
        // Full-line fiber split: zero-cross case and arbitrary external part C.
        // The nonzero-cross comparison is e2(R-c)+e2(c)+2c <= e2(R).
        for (ll R = 3 * m + 2; R <= 4 * m - 2; ++R) {
            ++profileChecks;
            ck(e2(m, m + 1) + e2(m, R - m - 1) <= e2(m, R), "fiber-zero-cross",
               m, 3, R);
            for (ll c = 1; c <= R - (m + 2); ++c) {
                ++profileChecks;
                ck(e2(m, R - c) + e2(m, c) + 2 * c <= e2(m, R), "fiber-cross", m, 3,
                   c);
            }
        }
        // The bridge size R=3m+2 has a separate no-full-line split.
        {
            const ll R = 3 * m + 2, target = e2(m, R), b = R - (m + 1);
            ++profileChecks;
            ck(R * (m * m - 2 * m + R) / m <= target, "bridge-spread-cap-m", m,
               3, R);
            ++profileChecks;
            ck(m * (m + 1) - 2 * (m - 1) + e2(m, b) + 2 * b <= target,
               "bridge-nonclique-m+1", m, 3, R);
        }
        // No-full-line fourth-row cases: the small-cap spread bound, the
        // non-clique (m+1)-slice loss, and the middle-slice split.
        for (ll t = 0; t <= m - 5; ++t) {
            ll R = 3 * m + 3 + t, target = e2(m, R), b = R - (m + 1);
            if (t == 0) {
                ++profileChecks;
                ck(4 * R <= target, "fourth-small-degree", m, 3, R);
            } else {
                ll cap = t + 3;
                ++profileChecks;
                ck(R * (cap * cap - 2 * cap + R) <= cap * target,
                   "fourth-small-spread", m, 3, R);
            }
            ++profileChecks;
            ck(m * (m + 1) - 2 * (m - 1) + e2(m, b) + 2 * b <= target,
               "fourth-nonclique-m+1", m, 3, R);
            for (ll a = t + 4; a <= m; ++a) {
                ++profileChecks;
                ck(gz(m, a) + gz(m, R - a) + 2 * (R - a) <= target,
                   "fourth-middle-split", m, 3, a);
            }
        }
        // Shifted F3 split through 6m, under the largest-slice degree
        // hypothesis.
        const ll anchor = 3 * m + 3;
        for (ll R = anchor + 1; R <= 6 * m; ++R)
            for (ll a = 1; a < R; ++a)
                if (4 * a >= 3 * m + 5) {
                    ++slopeChecks;
                    ck(f3(m, a) + f3(m, R - a) + 2 * (R - a) <= f3(m, R),
                       "shifted-slope", m, 3, R);
                }
        // Light slices: boundary >= k' m q - GZ(m,q), for q <= 3m+2.
        for (ll kp = 2; kp <= M; ++kp)
            for (ll q = 0; q <= 3 * m + 2; ++q) {
                scalarChecks += 2;
                ll bd = kp * m * q - gz(m, q);
                ck(3 * bd >= (3 * (kp - 1) * m - 5) * q, "light-weight", m, kp,
                   q);
                ck(3 * q <= bd, "light-positive", m, kp, q);
            }
        ll m0 = 3 * m * m - 3 * m;
        scalarChecks += 11;
        ck(3 * m - 5 > 0, "light-coeff", m, 3);
        ck(3 * (3 * m - 5) * 6 * m >= 6 * Y(m, 3), "all-small-at-6m", m, 3);
        ck((m + 1) * (m + 1) - 6 * m >= 1, "H-count-cap", m, 3);
        ck(m * m - 3 * m >= 4, "HL-disjoint", m, 3);
        ck(3 * m0 >= Y(m, 3), "b>=3", m, 3);
        ck(2 * m0 + (m - 1) * 3 * m >= Y(m, 3), "b2-a0", m, 3);
        ck(2 * m0 + m * (m + 1) >= Y(m, 3), "b2-a-positive", m,
           3); // margin m(m-5), equality at m=5
        ck(m0 + 3 * m * (m + 1) >= Y(m, 3), "b1-a-positive", m, 3);
        ck(m * (m + 2) * (m + 1) - (3 * m + 2) * (m - 3) >= Y(m, 3), "b0-a1", m,
           3);
        ck(6 * m * (m + 1) >= Y(m, 3), "b0-a>=2", m, 3);
        // In b=1,a=0, the middle slice has q_t >= D=3m+3; q_t=3m+2 is
        // inadmissible.
        ck(m0 + m * (3 * m + 3) >= Y(m, 3), "b1-a0-middle-min", m, 3,
           3 * m + 3);
        // k>=4 induction scalar: Y(k-1) >= increment 3m(m+1), hence
        // 2Y(k-1)>=Y(k).
        for (ll k = 4; k <= M; ++k) {
            ++scalarChecks;
            ck(Y(m, k - 1) >= 3 * m * (m + 1), "induction-step", m, k);
        }
    }
    std::printf("profile=%lld slope=%lld light/HML=%lld total=%lld "
                "failures=%lld m=5..%lld\n",
                profileChecks, slopeChecks, scalarChecks, checks, fail, M);
    return fail ? 1 : 0;
}
