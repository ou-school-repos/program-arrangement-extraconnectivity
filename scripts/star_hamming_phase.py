"""Verify star-Hamming phase transitions and rook-star
dominance over the Hamming ball across parameter regimes.

Catalogue comparisons are optional because generated catalogues are not
checked in.  Generate one with, for example,

    ./bin/pattern_catalogue 5 > r5.txt

then pass ``--catalogue 5=r5.txt,KMAX,MMAX`` (repeat for more catalogues).
"""

import argparse
import math
import re
from math import comb
from pathlib import Path

# pylint: disable=redefined-outer-name


def E(r):
    """Binary digit sum (popcount sum) for R."""
    return sum(bin(i).count("1") for i in range(r))


def C(r):
    """Hamming capacity for R."""
    return (r - 1) + sum(i.bit_length() for i in range(r)) - E(r)


def bal(n, parts):
    """Balanced allocation of n items into parts bins."""
    q, rem = divmod(n, parts)
    return [q + 1] * rem + [q] * (parts - rem)


def rookX(r, k, m):
    """Rook-star collision count; None if infeasible."""
    n = r - 1
    if n > k * m:
        return None
    return (
        comb(n, 2)
        - sum(comb(x, 2) for x in bal(n, min(k, n)))
        - sum(comb(x, 2) for x in bal(n, m))
    )


def load(fn, expected_radius):
    """Load and validate a pattern-catalogue output file."""
    header = re.compile(r"^R=(\d+) host=A\((\d+),(\d+)\).*signatures=(\d+)")
    signatures = set()
    metadata = None
    with open(fn, encoding="utf-8") as catalogue:
        for line in catalogue:
            match = header.match(line)
            if match:
                if metadata is not None:
                    raise ValueError(f"{fn}: duplicate pattern-catalogue header")
                metadata = tuple(map(int, match.groups()))
            elif line[:1].isdigit():
                values = tuple(map(int, line.split()[:4]))
                if len(values) == 4:
                    signatures.add(values)
    if metadata is None:
        raise ValueError(f"{fn}: missing pattern-catalogue metadata")
    radius, host_n, host_k, advertised = metadata
    if radius != expected_radius:
        raise ValueError(f"{fn}: expected R={expected_radius}, found R={radius}")
    if len(signatures) != advertised:
        raise ValueError(
            f"{fn}: advertised {advertised} signatures, parsed {len(signatures)}"
        )
    return host_n, host_k, [(d, x, p, s - p) for d, x, p, s in signatures]


# 1) does B* from the catalogues equal the rook-star
#    formula whenever a star fits?
def catalogue_checks(catalogues):
    """Compare each supplied catalogue against feasible rook-star scores."""
    tot = ok = 0
    for R, fn, K, M in catalogues:
        host_n, host_k, sig = load(fn, R)
        host_m = host_n - host_k
        if not (host_k >= R - 1 and host_m >= R - 1) and (K > host_k or M > host_m):
            raise ValueError(
                f"{fn}: requested cells k<={K}, m<={M} exceed host "
                f"coverage k<={host_k}, m<={host_m}"
            )
        for k in range(1, K + 1):
            for m in range(1, M + 1):
                F = [(D, X) for D, X, p, e in sig if p <= k and e <= m]
                rx = rookX(R, k, m)
                if not F or rx is None:
                    continue
                best_score = max((m + 1) * D + X for D, X in F)
                rook_score = (m + 1) * (R - 1) + rx
                tot += 1
                ok += best_score == rook_score
                if best_score != rook_score:
                    print("mismatch", R, k, m, best_score, rook_score)
    print(f"B* = balanced rook-star score in {ok}/{tot} star-feasible cells")


def main():
    """Run analytic phase checks and optional catalogue comparisons."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--catalogue",
        action="append",
        default=[],
        metavar="R=PATH,KMAX,MMAX",
        help="compare one generated catalogue against feasible cells; repeatable",
    )
    args = parser.parse_args()
    catalogues = []
    for item in args.catalogue:
        try:
            spec, kmax, mmax = item.rsplit(",", 2)
            radius, filename = spec.split("=", 1)
            catalogues.append((int(radius), filename, int(kmax), int(mmax)))
        except ValueError as error:
            parser.error(f"invalid --catalogue {item!r}: {error}")

    missing = [
        filename for _, filename, _, _ in catalogues if not Path(filename).is_file()
    ]
    if missing:
        parser.error("missing catalogue file(s): " + ", ".join(missing))

    if catalogues:
        catalogue_checks(catalogues)
    else:
        print("Catalogue comparison skipped; pass --catalogue R=PATH,KMAX,MMAX.")


def _analytic_phase_report():
    """Run the independent formula-only phase calculations."""
    # 2) smallest R where the rook-star strictly beats
    #    the Hamming ball with the gate open (k,m <= 60)
    hits = []
    for R in range(2, 300):
        d = (R - 1).bit_length()
        XH = C(R) - E(R)
        for k in range(d, 61):
            for m in range(d, 61):
                rx = rookX(R, k, m)
                if rx is None:
                    continue
                gate = (E(R) - (R - 1)) * (m + 1)
                if gate < rx - XH:
                    hits.append(
                        (
                            R,
                            k,
                            m,
                            (R * k - E(R)) * m - C(R),
                            (R * k - R + 1) * m - (R - 1) - rx,
                        )
                    )
        if hits:
            break
    print("first gate-open R where a star beats Hamming:", hits[:6])
    print(
        "\nTall regime (k >= R-1): m-values"
        " (gate open, m>=d) where the balanced star"
        " beats the Hamming ball; t(N,m)=Turan number"
    )
    for R in [18, 20, 24, 32, 48, 64, 100, 128, 256]:
        d = (R - 1).bit_length()
        k = R - 1
        w = [
            m
            for m in range(d, 2000)
            if (E(R) - (R - 1)) * (m + 1) < rookX(R, k, m) - (C(R) - E(R))
        ]
        approx = R / (math.log2(R) - 2)
        mw = f"[{min(w)},{max(w)}]" if w else "none"
        hstart = max(w) + 1 if w else d
        print(
            f"R={R:4d} d={d}: star wins for m in {mw}"
            f"  (Hamming from m={hstart};"
            f" R/(log2 R - 2)={approx:.1f})"
        )


if __name__ == "__main__":
    main()
    _analytic_phase_report()
