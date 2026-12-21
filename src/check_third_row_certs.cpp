// Symbolic nonnegative-coefficient certificates for the third-row proof
// (docs/2026-12-20-third-row.md) on the range 4 m >= 9 s, s >= 1, m >= 4.
//
// A polynomial in (u) or (v, w) with only nonnegative coefficients is >= 0 on
// the whole family.  For each fixed s < S0 (and t < S0 for Q and the grid
// endpoint) we find the least start m0 >= ceil(100 s / 43) with m = m0 + u
// certified; the skipped m are listed (excluded by (H) or covered by the
// rounding of the degree-forced a).  For s >= S0 we substitute s = S0 + v, 43 m
// = 100 s + w. usage: check_third_row_certs     (prints one line per family,
// exit 1 on failure)
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
#include <utility>
#include <vector>

using i128 = __int128;
struct Frac {
    i128 n = 0, d = 1;
    Frac() = default;
    explicit Frac(long long x) : n(x), d(1) {}
    Frac(i128 a, i128 b) {
        if (b < 0) {
            a = -a;
            b = -b;
        }
        i128 g = std::gcd(a < 0 ? -a : a, b);
        if (g == 0)
            g = 1;
        n = a / g;
        d = b / g;
    }
};
Frac operator+(Frac a, Frac b) {
    return Frac(a.n * b.d + b.n * a.d, a.d * b.d);
}
Frac operator*(Frac a, Frac b) { return Frac(a.n * b.n, a.d * b.d); }

// Polynomial in two variables (x, y), exponent pairs.
struct P {
    std::map<std::pair<int, int>, Frac> t;
    P() = default;
    explicit P(long long c) {
        if (c != 0)
            t[{0, 0}] = Frac(c);
    }
};
P operator+(const P &a, const P &b) {
    P r = a;
    for (auto &[k, c] : b.t) {
        auto it = r.t.find(k);
        Frac s = (it == r.t.end() ? Frac(0) : it->second) + c;
        if (s.n == 0)
            r.t.erase(k);
        else
            r.t[k] = s;
    }
    return r;
}
P operator*(const P &a, const P &b) {
    P r;
    for (auto &[k1, c1] : a.t)
        for (auto &[k2, c2] : b.t) {
            std::pair<int, int> k{k1.first + k2.first, k1.second + k2.second};
            Frac s = (r.t.count(k) ? r.t[k] : Frac(0)) + c1 * c2;
            if (s.n == 0)
                r.t.erase(k);
            else
                r.t[k] = s;
        }
    return r;
}
P operator-(const P &a, const P &b) { return a + b * P(-1); }
P operator*(long long c, const P &a) { return P(c) * a; }
P operator+(const P &a, long long c) { return a + P(c); }
P operator+(long long c, const P &a) { return P(c) + a; }
P operator-(const P &a, long long c) { return a - P(c); }
P operator-(long long c, const P &a) { return P(c) - a; }
P operator*(const P &a, long long c) { return a * P(c); }
P pw(const P &a, int e) {
    P r(1);
    for (int i = 0; i < e; i++)
        r = r * a;
    return r;
}
P frac(long long n, long long d, const P &a) { // (n/d) * a
    P r;
    for (auto &[k, c] : a.t)
        r.t[k] = c * Frac(n, d);
    return r;
}
bool nonneg(const P &a) {
    for (auto &[k, c] : a.t)
        if (c.n < 0)
            return false;
    return true;
}

P quartic(const P &m, const P &t) {
    return 4 * pw(m, 4) - 4 * pw(m, 3) * t - 12 * pw(m, 2) * pw(t, 2) -
           12 * pw(m, 2) * t - 24 * pw(m, 2) + 2 * m * pw(t, 3) +
           6 * m * pw(t, 2) - 18 * m * t - 32 * m + pw(t, 4) + 6 * pw(t, 3) +
           9 * pw(t, 2) - 4 * t - 13;
}
P grid(const P &m, const P &t) {
    return 2 * (2 * m - t) * (m - 2 * t) - 2 * m - 2 * t - 20;
}
P hyp(const P &m, const P &s) {
    return 2 * pw(m, 2) - 4 * s * m - pw(s, 2) - 3 * s - 4;
}
std::vector<P> generals(const P &m, const P &s) {
    P d = 2 * m + 2 + s, t0 = 2 * pw(m, 2) + 4 * m + pw(s, 2) + 3 * s,
      h = 2 * m + 1 + s;
    P n2 = (m + 2) * (m + 1), sg = 2 * m + pw(s, 2) + 3 * s - s * m;
    return {3 * d * m - 2 * t0,
            (m - 1) * d - sg,
            (m + 1) * m - sg,
            3 * m + 3 - d,
            t0 - 3 * s * m,
            2 * d * m - t0,
            m * (n2 - 1) - 3 * d * m + t0,
            n2 - 2 * h,
            (m - 1) * (n2 - 2 * h),
            10 * pw(m, 2) - 22 * m - 6 * s * m + 2 * pw(s, 2) + 6 * s,
            4 * pw(m, 2) + 2 * m + 3 * s * m - pw(s, 2) - 3 * s - 12 * m,
            3 * pw(m, 2) - 4 * m * s + 14 * m - 12 * s - 41,
            3 * m - 2 * s - 6,
            m - s - 3};
}
P var(int which) {
    P r;
    r.t[which == 0 ? std::pair<int, int>{1, 0} : std::pair<int, int>{0, 1}] =
        Frac(1);
    return r;
}

bool ok(const std::vector<P> &v) {
    return std::all_of(v.begin(), v.end(),
                       [](const P &e) { return nonneg(e); });
}
long long hval(long long m, long long s) {
    return 2 * m * m - 4 * s * m - s * s - 3 * s - 4;
}

// Skipped (m,t) with (H): the degree-forced a (2a-2 >= ceil((G+1)/R), a >= t+1)
// keeps the regime-C deficit 2(-a^2+am+at+3a-mt-2m-t-3) >= 0 on [a, m].
bool rounding_ok(long long m, long long t) {
    long long R = 2 * m + 2 + t, G = 2 * m * m + 4 * m + t * t + 3 * t;
    long long deg = (G + 1 + R - 1) / R, a0 = (deg + 2 + 1) / 2;
    for (long long a = std::max(a0, t + 1); a <= m; a++)
        if (2 * (-a * a + a * m + a * t + 3 * a - m * t - 2 * m - t - 3) < 0)
            return false;
    return true;
}

int main(int argc, char **argv) {
    // usage: check_third_row_certs [A B S0]  range A*m >= B*s (default 4 9 30)
    const long long A = argc > 3 ? atoll(argv[1]) : 4,
                    B = argc > 3 ? atoll(argv[2]) : 9;
    const int S0 = argc > 3 ? atoi(argv[3]) : 30;
    int bad = 0;
    P u = var(0), v = var(0), w = var(1);
    for (int pass = 0; pass < 2; pass++) {
        const char *name = pass == 0 ? "generals" : "Q and grid";
        auto fn = [&](const P &m, const P &s) {
            return pass == 0 ? generals(m, s)
                             : std::vector<P>{quartic(m, s), grid(m, s)};
        };
        for (long long s = 1; s < S0; s++) {
            long long lo = (B * s + A - 1) / A, m0 = lo;
            while (!ok(fn(P(m0) + u, P(s))))
                m0++;
            std::printf("%s s=%lld m0=%lld skipped:", name, s, m0);
            for (long long m = std::max(4LL, lo); m < m0; m++)
                std::printf(" (%lld,%lld,H%s)", m, s,
                            hval(m, s) < 0 ? " false" : " ok");
            std::printf("\n");
            if (pass == 1)
                for (long long m = std::max(4LL, lo); m < m0; m++)
                    if (hval(m, s) >= 0 && !rounding_ok(m, s))
                        std::printf("  ROUNDING FAILS at (%lld,%lld)\n", m, s),
                            bad++;
        }
        P s = P(S0) + v, m = frac(1, A, B * s + w);
        bool good = ok(fn(m, s));
        std::printf("%s s>=%d: %s\n", name, S0, good ? "ok" : "NEGATIVE");
        bad += !good;
    }
    std::printf("H-false points in range (the excluded (m,s)):");
    for (long long s1 = 1; s1 < S0; s1++)
        for (long long m1 = std::max(4LL, (B * s1 + A - 1) / A); m1 < 600; m1++)
            if (hval(m1, s1) < 0)
                std::printf(" (%lld,%lld)", m1, s1);
    std::printf("\n");
    P s = P(S0) + v, m = frac(1, A, B * s + w);
    bool hh = nonneg(hyp(m, s));
    std::printf("(H) at s>=%d family: %s\n", S0, hh ? "ok" : "NEGATIVE");
    bad += !hh;
    return bad ? 1 : 0;
}
