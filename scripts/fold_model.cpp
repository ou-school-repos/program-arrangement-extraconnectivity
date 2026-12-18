// Folded down-set model for the arrangement-graph vertex profile.
//
//   Phi_model(R) = min over down-sets T of [m+1]^k, |T|=R, of  N_K(T) +
//   kappa(T)
//
// N_K is the vertex boundary in the Hamming graph K_{m+1}^k; kappa(T) is the
// minimum folding cost: nonzero abstract symbols (p,a) get one of m real
// colours (symbols the base word does not use) such that symbols sharing a word
// of T, or a coordinate, differ (hard), and each external corner w (mu(w)>=2
// lines meeting T) whose nonzero entries repeat a colour costs mu(w)-1.
// Phi_A <= Phi_model holds always (each coloured down-set is a real set;
// identity |N_A| = |N_K| + Lambda, see scripts/check_folding_identity.py), so a
// minimum here is an UPPER bound.  Equality is only the folded-compression
// CONJECTURE (false as stated at A(4,2), R=7): finding nothing below an
// incumbent does not by itself certify the incumbent as a lower bound.
//
// Every down-set is visited once up to coordinate permutation: arm lengths
// are nonincreasing, and equal-arm permutations are tie-broken by requiring
// the lexicographically least sorted cell-code list (isCanonical).  Since a
// canonical set has canonical sorted prefixes, noncanonical prefixes are pruned
// during the walk.  Boundary is maintained incrementally.
//
// Build: g++ -O2 -o build/fold_model scripts/fold_model.cpp
// Usage: fold_model n k RMAX [UB_R=value ...]   e.g.  fold_model 10 5 26
// UB26=298
//   UB_R seeds the incumbent for size R; the output then says whether the model
//   found anything strictly below it (counterexample to that bound).
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iterator>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
static int n_, k_, m_, q_, RMAX, NW;
static vector<int> pw;
static vector<char> inT;
static vector<int> mu, lineCnt;
static int nb = 0, sz = 0;
static vector<int> cells; // cells of T in insertion order
static vector<int> addable;
static vector<int> curArm,
    armHistory; // per-coordinate max digit+1, with undo stack
static long long nodes = 0, leavesEval = 0;
static vector<int> best, bestNK, bestKappa;
static vector<vector<int>> bestSet;
static vector<char> hasUB;
static int lineId(int w, int p) {
    int hi = w / pw[p + 1], lo = w % pw[p];
    return p * pw[k_ - 1] + hi * pw[p] + lo;
}
static void addCell(int c) {
    inT[c] = 1;
    if (mu[c] >= 1)
        nb--;
    for (int p = 0; p < k_; p++) {
        int d = (c / pw[p]) % q_;
        armHistory[static_cast<size_t>(sz) * k_ + p] = curArm[p];
        if (d + 1 > curArm[p])
            curArm[p] = d + 1;
        int L = lineId(c, p);
        if (lineCnt[L]++ == 0) {
            int base = c - d * pw[p];
            for (int a = 0; a < q_; a++) {
                int w = base + a * pw[p];
                if (++mu[w] == 1 && !inT[w])
                    nb++;
            }
        }
    }
    sz++;
    cells.push_back(c);
}
static void delCell(int c) {
    for (int p = k_ - 1; p >= 0; p--) {
        int L = lineId(c, p);
        if (--lineCnt[L] == 0) {
            int base = c - ((c / pw[p]) % q_) * pw[p];
            for (int a = 0; a < q_; a++) {
                int w = base + a * pw[p];
                if (--mu[w] == 0 && !inT[w])
                    nb--;
            }
        }
    }
    if (mu[c] >= 1)
        nb++;
    inT[c] = 0;
    sz--;
    for (int p = 0; p < k_; p++)
        curArm[p] = armHistory[static_cast<size_t>(sz) * k_ + p];
    cells.pop_back();
}
static bool eligible(int u) { // u not in T; all prerequisites present
    if (inT[u])
        return false;
    int nzc = 0, nzp = -1;
    for (int p = 0; p < k_; p++) {
        int x = (u / pw[p]) % q_;
        if (x > 0) {
            nzc++;
            nzp = p;
            if (!inT[u - pw[p]])
                return false;
        }
    }
    if (nzc == 1 && nzp > 0 && !inT[(u / pw[nzp]) % q_ * pw[nzp - 1]])
        return false; // arms nonincreasing
    return true;
}
// ---- folding cost ---------------------------------------------------------
static int kappaMin(int cutoff) { // min kappa strictly < cutoff, or -1 if none
    vector<int> side(curArm.begin(), curArm.begin() + k_);
    vector<int> off(k_ + 1, 0);
    for (int p = 0; p < k_; p++)
        off[p + 1] = off[p] + side[p] - 1;
    int N = off[k_];
    if (N <= m_)
        return 0 < cutoff ? 0 : -1;
    auto sid = [&](int p, int a) { return off[p] + a - 1; };
    vector<vector<char>> hard(N, vector<char>(N, 0));
    for (int p = 0; p < k_; p++)
        for (int a = 1; a < side[p]; a++)
            for (int b = a + 1; b < side[p]; b++)
                hard[sid(p, a)][sid(p, b)] = hard[sid(p, b)][sid(p, a)] = 1;
    for (int c : cells) {
        vector<int> nz;
        for (int p = 0; p < k_; p++) {
            int x = (c / pw[p]) % q_;
            if (x)
                nz.push_back(sid(p, x));
        }
        for (size_t i = 0; i < nz.size(); i++)
            for (size_t j = i + 1; j < nz.size(); j++)
                hard[nz[i]][nz[j]] = hard[nz[j]][nz[i]] = 1;
    }
    // corners: box words not in T with mu>=2 and >=2 nonzero entries
    vector<pair<vector<int>, int>> corners;
    vector<int> x(k_, 0);
    long long vol = accumulate(side.begin(), side.end(), 1LL,
                               [](long long a, long long b) { return a * b; });
    for (long long t = 0; t < vol; t++) {
        long long r = t;
        int w = 0;
        for (int p = 0; p < k_; p++) {
            x[p] = static_cast<int>(r % side[p]);
            r /= side[p];
            w += x[p] * pw[p];
        }
        if (inT[w] || mu[w] < 2)
            continue;
        vector<int> nz;
        for (int p = 0; p < k_; p++)
            if (x[p])
                nz.push_back(sid(p, x[p]));
        if (nz.size() >= 2)
            corners.push_back({nz, mu[w] - 1});
    }
    vector<int> deg(N, 0);
    vector<vector<int>> adj(N); // hard neighbours, so colouring skips a scan
    for (int i = 0; i < N; i++)
        for (int j = 0; j < N; j++)
            if (hard[i][j]) {
                deg[i]++;
                adj[i].push_back(j);
            }
    vector<int> order(N);
    for (int i = 0; i < N; i++)
        order[i] = i;
    sort(order.begin(), order.end(),
         [&](int a, int b) { return deg[a] > deg[b]; });
    vector<int> pos(N);
    for (int i = 0; i < N; i++)
        pos[order[i]] = i;
    vector<vector<int>> byLast(
        N); // corner indices checked when last symbol coloured
    for (size_t ci = 0; ci < corners.size(); ci++) {
        const auto &nz = corners[ci].first;
        int last = *max_element(nz.begin(), nz.end(),
                                [&](int a, int b) { return pos[a] < pos[b]; });
        byLast[last].push_back((int)ci);
    }
    vector<int> col(N, -1);
    vector<int> colorCount(m_, 0);
    int bestK = cutoff; // want < cutoff
    bool found = false;
    // recursive lambda via std::function-free manual stack
    struct Rec {
        static void go(int i, int cost, int maxc, int m, int Nn,
                       vector<int> &orderRef, vector<int> &colRef,
                       vector<vector<int>> &adjRef,
                       vector<vector<int>> &byLastRef,
                       vector<pair<vector<int>, int>> &cornersRef,
                       vector<int> &cntRef, int &bestKRef, bool &foundRef) {
            if (cost >= bestKRef)
                return;
            if (i == Nn) {
                bestKRef = cost;
                foundRef = true;
                return;
            }
            // Every same-colour pair of nonzero symbols is charged to a
            // distinct external corner, so final kappa >= sum_c C(r_c,2).
            // Water-fill the remaining vertices into the current colour
            // classes to get a lower bound on that pair count.
            if (m > 0 && m <= 8) {
                int cts[8];
                for (int j = 0; j < m; j++)
                    cts[j] = cntRef[j];
                for (int j = 1; j < m; j++) {
                    int val = cts[j], jj = j - 1;
                    while (jj >= 0 && cts[jj] > val) {
                        cts[jj + 1] = cts[jj];
                        jj--;
                    }
                    cts[jj + 1] = val;
                }
                int lo = cts[0], hi = Nn;
                while (lo < hi) {
                    int mid = (lo + hi + 1) / 2;
                    int sum = 0;
                    for (int t = 0; t < m; t++)
                        sum += max(cts[t], mid);
                    if (sum <= Nn)
                        lo = mid;
                    else
                        hi = mid - 1;
                }
                int h = lo;
                int sumBase = 0;
                long long pairs = 0;
                for (int t = 0; t < m; t++) {
                    int val = max(cts[t], h);
                    sumBase += val;
                    pairs += 1LL * val * (val - 1) / 2;
                }
                int extra = Nn - sumBase;
                pairs += 1LL * extra * h;
                if (pairs >= bestKRef)
                    return;
            }
            int v = orderRef[i];
            unsigned long long forbidden = 0;
            if (m <= 64) {
                for (int u : adjRef[v]) {
                    int cu = colRef[u];
                    if (cu >= 0)
                        forbidden |= 1ULL << cu;
                }
            }
            const int cmax = min(m, maxc + 2);
            for (int c = 0; c < cmax; c++) {
                if (m <= 64 && ((forbidden >> c) & 1ULL))
                    continue;
                if (m > 64 &&
                    std::any_of(adjRef[v].begin(), adjRef[v].end(),
                                [&](int u) { return colRef[u] == c; }))
                    continue;
                colRef[v] = c;
                int add = 0;
                for (int ci : byLastRef[v]) {
                    const auto &nz = cornersRef[ci].first;
                    bool dup = false;
                    for (size_t a = 0; a < nz.size() && !dup; a++)
                        for (size_t b = a + 1; b < nz.size(); b++)
                            if (colRef[nz[a]] == colRef[nz[b]]) {
                                dup = true;
                                break;
                            }
                    if (dup)
                        add += cornersRef[ci].second;
                }
                cntRef[c]++;
                go(i + 1, cost + add, max(maxc, c), m, Nn, orderRef, colRef,
                   adjRef, byLastRef, cornersRef, cntRef, bestKRef, foundRef);
                cntRef[c]--;
                colRef[v] = -1;
            }
        }
    };
    Rec::go(0, 0, -1, m_, N, order, col, adj, byLast, corners, colorCount,
            bestK, found);
    return found ? bestK : -1;
}
// Proved lower bound (docs/folding-transfer.md): with e = sum of (side-1)
// nonzero symbols coloured by m colours, kappa >= min sum_c C(r_c,2),
// r_1+..+r_m = e, since two same-coloured nonzero symbols (different
// coordinates, not sharing a word of T) make the two-nonzero word a
// non-injective corner outside T.
static int kappaLB(int e) {
    if (e <= m_)
        return 0;
    int qq = e / m_, ss = e % m_;
    return ss * ((qq + 1) * qq / 2) + (m_ - ss) * (qq * (qq - 1) / 2);
}
static int sideExcess() {
    const int total = std::accumulate(curArm.begin(), curArm.begin() + k_, 0);
    return total - k_;
}
static int paretoCap = -1;
static vector<int> paretoMinNK(4096, 1 << 29);
static long long paretoCount = 0;
static long long sizeCount[64];
// True iff `cells` is the lexicographically least (as a sorted code list)
// among its images under coordinate permutations inside blocks of equal arm
// lengths.  Those permutations keep the arm lengths nonincreasing and are
// exactly the other visited members of the orbit.
static vector<int> canonDigs, canonMine, canonTrans;
static vector<int> canonArm, canonImage, canonGs, canonGn, canonSameCol;
static bool isCanonical() {
    const int *arm = curArm.data();
    int *image = canonImage.data();
    int *gs = canonGs.data(), *gn = canonGn.data();
    int ng = 0;
    for (int p = 0; p < k_; p++) {
        if (p > 0 && arm[p] == arm[p - 1]) {
            gn[ng - 1]++;
        } else if (p + 1 < k_ && arm[p + 1] == arm[p]) {
            gs[ng] = p;
            gn[ng] = 1;
            ng++;
        }
    }
    if (ng == 0)
        return true;

    const int m = (int)cells.size();
    int *digs = canonDigs.data();
    int *mine = canonMine.data();
    int *trans = canonTrans.data();
    for (int i = 0; i < m; i++) {
        mine[i] = cells[i];
        int x = cells[i];
        for (int p = 0; p < k_; p++) {
            digs[i * k_ + p] = x % q_;
            x /= q_;
        }
    }
    // Coordinates with identical columns (same digit in every cell) are
    // interchangeable without changing the transformed set; fix their relative
    // order to avoid redundant permutation branches.
    int *sameCol = canonSameCol.data();
    fill(sameCol, sameCol + k_ * k_, 0);
    for (int gi = 0; gi < ng; gi++) {
        int start = gs[gi], len = gn[gi];
        for (int p = start; p < start + len; p++)
            for (int r = p + 1; r < start + len; r++) {
                bool same = true;
                for (int i = 0; i < m && same; i++)
                    if (digs[i * k_ + p] != digs[i * k_ + r])
                        same = false;
                sameCol[p * k_ + r] = sameCol[r * k_ + p] = same ? 1 : 0;
            }
    }
    for (int p = 0; p < k_; p++)
        image[p] = p;
    auto check = [&]() -> bool {
        for (int i = 0; i < m; i++) {
            int code = 0;
            const int *row = digs + i * k_;
            for (int p = 0; p < k_; p++)
                code += row[p] * pw[image[p]];
            trans[i] = code;
        }
        sort(trans, trans + m);
        for (int i = 0; i < m; i++) {
            if (trans[i] < mine[i])
                return false;
            if (trans[i] > mine[i])
                return true;
        }
        return true;
    };
    auto enumerate = [&](auto &&self, int gi) -> bool {
        if (gi == ng)
            return check();
        int start = gs[gi], len = gn[gi];
        auto assign = [&](auto &&aself, int j, int used) -> bool {
            if (j == len)
                return self(self, gi + 1);
            int old = start + j;
            for (int k = 0; k < len; k++) {
                if (used & (1 << k))
                    continue;
                int dest = start + k;
                bool ok = true;
                for (int q = start; q < old; q++)
                    if (sameCol[old * k_ + q] && dest <= image[q]) {
                        ok = false;
                        break;
                    }
                if (!ok)
                    continue;
                image[old] = dest;
                if (!aself(aself, j + 1, used | (1 << k)))
                    return false;
            }
            image[old] = old;
            return true;
        };
        return assign(assign, 0, 0);
    };
    return enumerate(enumerate, 0);
}
static void leaf() {
    if (paretoCap >= 0 && sz == RMAX && nb <= paretoCap) {
        int kap = kappaMin(1 << 20);
        paretoCount++;
        if (kap >= 0 && kap < 4096 && nb < paretoMinNK[kap])
            paretoMinNK[kap] = nb;
    }
    int r = sz;
    if (r > RMAX)
        return;
    if (nb >= best[r])
        return;
    if (nb + kappaLB(sideExcess()) >= best[r])
        return;
    leavesEval++;
    int kap = kappaMin(best[r] - nb);
    if (kap >= 0 && nb + kap < best[r]) {
        best[r] = nb + kap;
        bestNK[r] = nb;
        bestKappa[r] = kap;
        bestSet[r] = cells;
    }
}
// Progress heartbeat on stderr (the results print only at the end).  Every
// 2^24 nodes: node count, kappa evaluations and the best value found so far
// for each size R.
static void progress() {
    fprintf(stderr, "[progress] nodes=%lld kappa=%lld best:", nodes,
            leavesEval);
    for (int r = 1; r <= RMAX; r++)
        if (best[r] < (1 << 29))
            fprintf(stderr, " %d:%d", r, best[r]);
    fprintf(stderr, "\n");
}
static void dfs(int last) {
    if ((++nodes & ((1LL << 24) - 1)) == 0)
        progress();
    if (!isCanonical())
        return;
    if (sz < 64)
        sizeCount[sz]++;
    if (sz >= 1)
        leaf();
    if (sz == RMAX)
        return;
    vector<int> cand;
    copy_if(addable.begin(), addable.end(), back_inserter(cand),
            [&](int c) { return c > last; });
    sort(cand.begin(), cand.end());
    for (int c : cand) {
        // remove c from addable, add c, push newly eligible covers.  The list
        // is saved and restored wholesale: child calls reorder it, so
        // truncating by length would drop the wrong elements.
        const vector<int> saved = addable;
        addable.erase(find(addable.begin(), addable.end(), c));
        addCell(c);
        vector<int> consider;
        for (int p = 0; p < k_; p++)
            if ((c / pw[p]) % q_ + 1 < q_)
                consider.push_back(c + pw[p]);
        {
            int nzc = 0, nzp = -1;
            for (int p = 0; p < k_; p++)
                if ((c / pw[p]) % q_) {
                    nzc++;
                    nzp = p;
                }
            if (nzc == 1 && nzp + 1 < k_) {
                int t = (c / pw[nzp]) % q_;
                consider.push_back(t * pw[nzp + 1]);
            }
        }
        sort(consider.begin(), consider.end());
        consider.erase(unique(consider.begin(), consider.end()),
                       consider.end());
        for (int u : consider)
            if (eligible(u) &&
                find(addable.begin(), addable.end(), u) == addable.end())
                addable.push_back(u);
        dfs(c);
        addable = saved;
        delCell(c);
    }
}
int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "usage: n k RMAX [UB<R>=<val>...]\n");
        return 2;
    }
    n_ = atoi(argv[1]);
    k_ = atoi(argv[2]);
    RMAX = atoi(argv[3]);
    m_ = n_ - k_;
    q_ = m_ + 1;
    pw.assign(k_ + 2, 1);
    for (int i = 1; i < k_ + 2; i++)
        pw[i] = pw[i - 1] * q_;
    NW = pw[k_];
    canonDigs.assign(static_cast<size_t>(RMAX + 1) * k_, 0);
    canonMine.assign(RMAX + 1, 0);
    canonTrans.assign(RMAX + 1, 0);
    canonArm.assign(k_, 1);
    curArm.assign(k_, 1);
    armHistory.assign(static_cast<size_t>(RMAX + 1) * k_, 1);
    canonImage.resize(k_);
    canonGs.assign(k_, 0);
    canonGn.assign(k_, 0);
    canonSameCol.assign(k_ * k_, 0);
    inT.assign(NW, 0);
    mu.assign(NW, 0);
    lineCnt.assign(k_ * pw[k_ - 1] + 1, 0);
    best.assign(RMAX + 1, 1 << 29);
    bestNK.assign(RMAX + 1, -1);
    bestKappa.assign(RMAX + 1, -1);
    bestSet.assign(RMAX + 1, {});
    hasUB.assign(RMAX + 1, 0);
    for (int i = 4; i < argc; i++) {
        int R, v;
        if (sscanf(argv[i], "UB%d=%d", &R, &v) == 2 && R <= RMAX) {
            best[R] = v;
            hasUB[R] = 1;
        }
    }
    if (getenv("PARETO"))
        paretoCap = atoi(getenv("PARETO"));
    addCell(0);
    for (int p = 0; p < k_; p++) {
        int u = pw[p];
        if (q_ > 1 && eligible(u))
            addable.push_back(u);
    }
    dfs(0);
    if (getenv("COUNTS")) {
        for (int r = 1; r <= RMAX && r < 64; r++)
            printf("count[%d]=%lld\n", r, sizeCount[r]);
    }
    printf("A(%d,%d) model, q=%d  (nodes=%lld, kappa evaluations=%lld)\n", n_,
           k_, q_, nodes, leavesEval);
    for (int r = 1; r <= RMAX; r++) {
        if (best[r] >= (1 << 29)) {
            printf("R=%2d no set\n", r);
            continue;
        }
        if (hasUB[r] && bestNK[r] < 0) {
            printf("R=%2d nothing below incumbent %d\n", r, best[r]);
            continue;
        }
        printf("R=%2d model=%d  (N_K=%d + kappa=%d)%s cells:", r, best[r],
               bestNK[r], bestKappa[r], hasUB[r] ? "  BELOW INCUMBENT" : "");
        for (int c : bestSet[r]) {
            printf(" ");
            for (int p = 0; p < k_; p++)
                printf("%d", (c / pw[p]) % q_);
        }
        printf("\n");
    }
    if (paretoCap >= 0) {
        printf("Pareto (R=%d, N_K<=%d, %lld sets): kappa -> min N_K, and "
               "N_K+kappa\n",
               RMAX, paretoCap, paretoCount);
        for (int kp = 0; kp < 4096; kp++)
            if (paretoMinNK[kp] < (1 << 29))
                printf("  kappa=%3d  min N_K=%3d  sum=%3d\n", kp,
                       paretoMinNK[kp], kp + paretoMinNK[kp]);
    }
    return 0;
}
