#!/usr/bin/env python3
"""Test two proposed steps toward the A(n,2) edge profile.

A is an n x n 0-1 matrix with zero diagonal, row sums r, column sums c, and
W(A) = sum r_i^2 + sum c_j^2. The profile conjecture says row filling
maximizes W at every weight R.

1. Majorization: for sorted r, pushing each row's ones into the rightmost
   off-diagonal columns maximizes sum c_j^2. This reduces the conjecture to
   partitions r, which are enumerated here.
2. Deletion induction (by step 1 only the rightmost matrices need it):
   removing row i and column i leaves a matrix on n-1 indices. The step closes
   for A if g_{n-1}(R - r_i - c_i) plus the removed part of W is at most g_n(R),
   where g is the row-filled value of W.
"""

import sys
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations_with_replacement

Matrix = list[int]  # one bit mask of columns per row


def rightmost(r: tuple[int, ...]) -> Matrix:
    n = len(r)
    rows = []
    for i, size in enumerate(r):
        mask, col = 0, n - 1
        while size:
            if col != i:
                mask |= 1 << col
                size -= 1
            col -= 1
        rows.append(mask)
    return rows


def sums(rows: Matrix) -> tuple[list[int], list[int]]:
    n = len(rows)
    return [m.bit_count() for m in rows], [
        sum(m >> j & 1 for m in rows) for j in range(n)
    ]


def weight(rows: Matrix) -> int:
    r, c = sums(rows)
    return sum(x * x for x in r) + sum(x * x for x in c)


def row_filled(n: int) -> list[int]:
    out = []
    for size in range(n * (n - 1) + 1):
        q, t = divmod(size, n - 1)
        r = [n - 1] * q + [t] + [0] * (n - q - 1)
        out.append(weight(rightmost(tuple(r[:n]))))
    return out


def all_matrices(n: int):
    cells = [(i, j) for i in range(n) for j in range(n) if i != j]
    for bits in range(1 << len(cells)):
        rows = [0] * n
        for k, (i, j) in enumerate(cells):
            if bits >> k & 1:
                rows[i] |= 1 << j
        yield rows


def check_majorization(n: int) -> int:
    """Exhaustive: the rightmost matrix has the largest W for its row sums."""
    bad, best = 0, {}
    for rows in all_matrices(n):
        key = tuple(m.bit_count() for m in rows)
        best[key] = max(best.get(key, 0), weight(rows))
    for key, value in best.items():
        order = tuple(sorted(key, reverse=True))
        bad += weight(rightmost(order)) != value
    return bad


def check_partitions(n: int) -> tuple[list[int], int, int, int]:
    """Every partition: sizes beating row filling, formula errors, stuck steps."""
    target, smaller = row_filled(n), row_filled(n - 1)
    best = [0] * len(target)
    wrong = none = rule = 0
    for parts in combinations_with_replacement(range(n - 1, -1, -1), n):
        r = parts
        at_least = [sum(1 for x in r if x >= k) for k in range(n + 1)]
        # Column sums of the rightmost matrix, read off the attained bound.
        square, previous = 0, 0
        for k in range(1, n + 1):
            total = sum(min(x, k) for x in r) - max(0, k + at_least[k] - n)
            square += (total - previous) ** 2
            previous = total
        size = sum(r)
        value = square + sum(x * x for x in r)
        if value > best[size]:
            best[size] = value
        rows = rightmost(r)
        wrong += weight(rows) != value
        some, top = step_closes(rows, smaller, target[size])
        none += not some
        rule += not top
    differ = [R for R in range(len(target)) if best[R] != target[R]]
    return differ, wrong, none, rule


def step_closes(rows: Matrix, smaller: list[int], value: int) -> tuple[bool, bool]:
    """Whether some index closes the step, and whether a max r+c index does."""
    r, c = sums(rows)
    size, total = sum(r), weight(rows)
    degree = [a + b for a, b in zip(r, c)]
    some = top = False
    for i in range(len(rows)):
        keep = ~(1 << i)
        rest = [m & keep for j, m in enumerate(rows) if j != i]
        left = size - degree[i]
        if left >= len(smaller):
            continue
        # weight() on the rectangle left by deleting row i and column i
        rr = [m.bit_count() for m in rest]
        cc = [sum(m >> j & 1 for m in rest) for j in range(len(rows)) if j != i]
        removed = total - sum(x * x for x in rr) - sum(x * x for x in cc)
        if smaller[left] + removed <= value:
            some = True
            top |= degree[i] == max(degree)
    return some, top


def slack(rows: Matrix, i: int, smaller: list[int], value: int) -> int:
    """g_n(R) minus the step bound for deleting index i; negative means stuck."""
    keep = ~(1 << i)
    rest = [m & keep for j, m in enumerate(rows) if j != i]
    left = sum(m.bit_count() for m in rest)
    cols = [sum(m >> j & 1 for m in rest) for j in range(len(rows))]
    inner = sum(m.bit_count() ** 2 for m in rest) + sum(x * x for x in cols)
    return value - smaller[left] - (weight(rows) - inner)


def tight_cases(n: int) -> None:
    """Which index closes the step, and where it closes with nothing to spare."""
    target, smaller = row_filled(n), row_filled(n - 1)
    choices = ("first", "last", "first or last", "max r+c")
    stuck = dict.fromkeys(choices, 0)
    tight = []
    cases = 0
    for r in combinations_with_replacement(range(n - 1, -1, -1), n):
        size = sum(r)
        if 2 * size > n * (n - 1):
            continue
        cases += 1
        rows = rightmost(r)
        # Deleting index 0 keeps the rightmost form: only full rows use column 0.
        rest = tuple(min(x, n - 2) for x in r[1:])
        assert [m >> 1 for m in rows[1:]] == rightmost(rest), r
        gap = [slack(rows, i, smaller, target[size]) for i in range(n)]
        degree = [a + b for a, b in zip(*sums(rows))]
        top = max(gap[i] for i in range(n) if degree[i] == max(degree))
        stuck["first"] += gap[0] < 0
        stuck["last"] += gap[-1] < 0
        stuck["first or last"] += max(gap[0], gap[-1]) < 0
        stuck["max r+c"] += top < 0
        if max(gap) == 0 and size:
            tight.append((r, weight(rows) == target[size]))
    short = [r for r, optimal in tight if not optimal]
    print(f"n={n}: {cases} partitions, stuck by index choice {stuck}")
    print(
        f"  best index has zero slack: {len(tight)}, of which not optimal: "
        f"{len(short)} {short[:6]}"
    )
    print(f"  with a full first row: {sum(r[0] == n - 1 for r, _ in tight)}")
    if n <= 6:
        print(f"  {[r for r, _ in tight]}")


def deleted(n: int, size: int, a: int, p: int) -> tuple[int, int]:
    """Cells and W removed with index 0: largest row count a, on p rows."""
    full = p - 1 if a == n - 1 else 0
    loss = a * a - a + full * full + (2 * n - 3) * full
    return a + full, loss + 2 * size - 2 * max(0, a + p - n)


def check_formula(n: int) -> int:
    """Partitions whose removed part differs from deleted()."""
    bad = 0
    for r in combinations_with_replacement(range(n - 1, -1, -1), n):
        rows = rightmost(r)
        cells, loss = deleted(n, sum(r), r[0], r.count(r[0]))
        rest = rightmost(tuple(min(x, n - 2) for x in r[1:]))
        bad += sum(r) - cells != sum(m.bit_count() for m in rest)
        bad += weight(rows) - weight(rest) != loss
    return bad


def check_arithmetic(top_n: int) -> None:
    """The step as an inequality in (n, size, a, p), over every feasible tuple."""
    smaller = row_filled(3)
    for n in range(4, top_n + 1):
        target = row_filled(n)
        tuples = bad = 0
        for a in range(1, n):
            for p in range(1, n + 1):
                low, high = p * a, p * a + (n - p) * (a - 1)
                for size in range(low, high + 1):
                    cells, loss = deleted(n, size, a, p)
                    tuples += 1
                    bad += smaller[size - cells] + loss > target[size]
        if bad or n % 20 == 0:
            print(f"arithmetic n={n}: {tuples} tuples, {bad} failures", flush=True)
        smaller = target
    print(f"arithmetic step checked for 4 <= n <= {top_n}")


def main() -> int:
    if sys.argv[1:2] == ["arithmetic"]:
        for n in range(3, 9):
            print(f"removed-part formula n={n}: {check_formula(n)} mismatches")
        check_arithmetic(int(sys.argv[2]))
        return 0
    if sys.argv[1:2] == ["tight"]:
        for n in range(4, int(sys.argv[2]) + 1):
            tight_cases(n)
        return 0
    top_n = int(sys.argv[1]) if len(sys.argv) > 1 else 11
    for n in (3, 4, 5):
        print(f"majorization n={n}: {check_majorization(n)} failures", flush=True)
    for n in range(4, 6):
        smaller, target = row_filled(n - 1), row_filled(n)
        none = rule = 0
        for rows in all_matrices(n):
            size = sum(m.bit_count() for m in rows)
            some, top = step_closes(rows, smaller, target[size])
            none += not some
            rule += not top
        print(f"deletion, all matrices n={n}: {none} stuck, {rule} stuck at max r+c")
    sizes = range(3, top_n + 1)
    with ProcessPoolExecutor(max_workers=4) as pool:
        for n, result in zip(sizes, pool.map(check_partitions, sizes)):
            differ, wrong, none, rule = result
            print(
                f"partitions n={n}: beat row filling {differ}, formula errors "
                f"{wrong}, stuck {none}, stuck at max r+c {rule}",
                flush=True,
            )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
