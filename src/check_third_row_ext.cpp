// Deficit check for extending the third-row profile lemma to R = 3m, 3m+1.
// GZ(R) - GZ(a) - GZ(R-a) - 2(R-a) over the split regimes a >= m+1 (b = R-a <=
// a).
//   g++ -O2 -std=c++17 -o ctext src/check_third_row_ext.cpp && ./ctext 80
#include <cstdio>
#include <cstdlib>
typedef long long ll;
ll GZ(ll m, ll x) {
    if (x <= m + 1)
        return x * (x - 1);
    if (x <= 2 * m + 1)
        return (m + 1) * m + (x - m) * (x - m - 1);
    ll t = x - 2 * m - 2;
    return 2 * m * m + 4 * m + t * t + 3 * t;
}
int main(int argc, char **argv) {
    int MAXM = argc > 1 ? atoi(argv[1]) : 60;
    int bad = 0;
    for (int m = 4; m <= MAXM; m++)
        for (int e = 0; e < 2; e++) {
            ll R = 3 * m + e;
            for (ll a = m + 1; a < R; a++) {
                ll b = R - a;
                ll d = GZ(m, R) - GZ(m, a) - GZ(m, b) - 2 * b;
                if (d < 0 || (a == m + 1 && d < 2)) {
                    if (a != m + 1)
                        printf("OTHER ");
                    if (bad++ < 3 || a != m + 1)
                        printf("m=%d R=%lld a=%lld b=%lld deficit=%lld\n", m, R,
                               a, b, d);
                }
            }
        }
    printf("failures: %d\n", bad);
}
