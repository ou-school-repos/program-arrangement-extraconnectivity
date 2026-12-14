#!/usr/bin/env python3
"""Enumerate the tight multi-slice D=55 stratum of A(10,5), R=26.

Conditional on the maximum-defect classification and tight-slice nesting,
each slice is a classified maximum-defect set and its coordinate symbol sets
are contained in those of the largest slice. This script enumerates those
shapes, all compatible symbol labellings, and computes the exact boundary.
"""

from __future__ import annotations

from collections import Counter
from itertools import permutations, product

N, K, R = 10, 5, 26
PARTITIONS = (
    (8, 8, 8, 2),
    (9, 9, 8),
    (10, 8, 8),
    (12, 12, 2),
    (13, 12, 1),
    (16, 8, 2),
    (16, 9, 1),
)


def E(r: int) -> int:
    return sum(i.bit_count() for i in range(r))


def shapes(r: int) -> set[tuple[tuple[int, ...], ...]]:
    """Type I/II classified shapes, padded to four coordinates."""
    out = set()
    d = (r - 1).bit_length()
    if d <= 4:
        out.add(
            tuple(
                tuple((v >> p) & 1 for p in range(d)) + (0,) * (4 - d) for v in range(r)
            )
        )
    for j in range(1, 5):
        a = r - (1 << j)
        if not (1 <= a <= (1 << (j - 1))):
            continue
        row = []
        for v in range(1 << (j - 1)):
            for top in (0, 1):
                row.append(
                    tuple((v >> p) & 1 for p in range(j - 1)) + (top,) + (0,) * (4 - j)
                )
        for v in range(a):
            row.append(
                tuple((v >> p) & 1 for p in range(j - 1)) + (2,) + (0,) * (4 - j)
            )
        out.add(tuple(sorted(row)))
    oriented = set()
    for shape in out:
        for order in permutations(range(4)):
            oriented.add(tuple(sorted(tuple(w[p] for p in order) for w in shape)))
    return oriented


def defect(words: tuple[tuple[int, ...], ...]) -> int:
    return sum(len(words) - len({w[:p] + w[p + 1 :] for w in words}) for p in range(4))


def realize(shape, pools):
    """All word sets obtained by coordinatewise symbol injections into pools."""
    choices = []
    for p in range(4):
        labels = sorted({w[p] for w in shape})
        choices.append((p, labels, tuple(permutations(pools[p], len(labels)))))
    for assignments in product(*(c[2] for c in choices)):
        maps = [
            {label: val for label, val in zip(labels, vals)}
            for (_, labels, _), vals in zip(choices, assignments)
        ]
        words = tuple(sorted(tuple(maps[p][w[p]] for p in range(4)) for w in shape))
        if len(set(words)) != len(words):
            continue
        if any(len(set(w)) != 4 for w in words):
            continue
        yield words


def realize_large(shape):
    """Canonical L embeddings, modulo free-symbol relabelling.

    Fix the all-zero point to (0,1,2,3) and its fifth-coordinate label to 9.
    The remaining five symbols may be globally permuted, so restricted-growth
    assignments enumerate one representative of each equality pattern.
    """
    labels_by_coord = [sorted({w[p] for w in shape}) for p in range(4)]
    if any(0 not in labels for labels in labels_by_coord):
        return
    nodes = [
        (p, value)
        for p, labels in enumerate(labels_by_coord)
        for value in labels
        if value
    ]
    node_index = {node: i for i, node in enumerate(nodes)}
    assigned = []
    used_by_coord = [set() for _ in range(4)]

    def rec(i, max_color):
        if i == len(nodes):
            maps = [
                {
                    value: (p if value == 0 else assigned[node_index[(p, value)]])
                    for value in labels_by_coord[p]
                }
                for p in range(4)
            ]
            words = tuple(sorted(tuple(maps[p][w[p]] for p in range(4)) for w in shape))
            if all(len(set(w)) == 4 for w in words):
                yield words
            return
        p, _value = nodes[i]
        for color in range(4, min(max_color + 2, 9)):
            if color in used_by_coord[p]:
                continue
            assigned.append(color)
            used_by_coord[p].add(color)
            yield from rec(i + 1, max(max_color, color))
            used_by_coord[p].remove(color)
            assigned.pop()

    yield from rec(0, 3)


def boundary(words, index, adj):
    chosen = 0
    hood = 0
    for w in words:
        i = index[w]
        chosen |= 1 << i
        hood |= adj[i]
    return (hood & ~chosen).bit_count()


def graph_data():
    vertices = tuple(permutations(range(N), K))
    index = {w: i for i, w in enumerate(vertices)}
    adj = []
    for w in vertices:
        used = set(w)
        mask = 0
        for p in range(K):
            for a in range(N):
                if a not in used:
                    mask |= 1 << index[w[:p] + (a,) + w[p + 1 :]]
        adj.append(mask)
    return index, adj


def one_partition(part, index, adj, target_defect=55):
    largest = max(part)
    rest = list(part)
    rest.remove(largest)
    counts = Counter()
    total = 0
    min_b = 10**9

    seen_large = set()
    for shape in shapes(largest):
        if defect(shape) != E(largest):
            raise AssertionError((largest, shape, defect(shape), E(largest)))
        for large in realize_large(shape):
            if large in seen_large:
                continue
            seen_large.add(large)
            pools = tuple(tuple(sorted({w[p] for w in large})) for p in range(4))
            large_words = set(large)
            # A slice of size largest is the full L. Smaller slices range over
            # every classified maximum-defect shape nested coordinatewise in L.
            layer_options = []
            for size in rest:
                opts = set()
                for sh in shapes(size):
                    if defect(sh) != E(size):
                        raise AssertionError((size, sh))
                    opts.update(
                        candidate
                        for candidate in realize(sh, pools)
                        if set(candidate) <= large_words
                    )
                layer_options.append(tuple(sorted(opts)))
            if any(not opts for opts in layer_options):
                continue

            # Coordinatewise relabelling above can generate duplicate L's.
            # Deduplicate complete parent sets at the outer loop below.
            for extra in product(*layer_options):
                layers = [large, *extra]
                # Choose distinct fifth-coordinate symbols by Cartesian product.
                valid_qs = []
                for layer in layers[1:]:
                    support = {a for w in layer for a in w}
                    valid_qs.append(tuple(q for q in range(N) if q not in support))
                for qs_tail in product(*valid_qs):
                    qs = (9,) + qs_tail
                    if len(set(qs)) != len(qs):
                        continue
                    parent = tuple(
                        sorted((q,) + w for q, layer in zip(qs, layers) for w in layer)
                    )
                    if len(parent) != R:
                        continue
                    d = K * R - sum(
                        len({w[:p] + w[p + 1 :] for w in parent}) for p in range(K)
                    )
                    if d != target_defect:
                        continue
                    b = boundary(parent, index, adj)
                    total += 1
                    counts[b] += 1
                    if b < min_b:
                        min_b = b
    return total, counts, min_b


def main():
    index, adj = graph_data()
    overall = 10**9
    dist = Counter()
    for part in PARTITIONS:
        total, counts, best = one_partition(part, index, adj)
        print(
            f"{part}: count={total} min_boundary={best if total else 'none'} "
            f"max_X={650 - 330 - best if total else 'none'}",
            flush=True,
        )
        overall = min(overall, best)
        dist.update(counts)
    print("distribution", dict(sorted(dist.items())))
    print("overall", overall)


if __name__ == "__main__":
    main()
