"""Brute-force check of partial-star cuts in A(n,k).

No code is shared with the C++ tools.  The script enumerates small arrangement
graphs, verifies the two-component structure of the full-Star cut and its
boundary formula, samples partial stars, checks connectivity of the far stratum,
and recounts the explicit Rook-Star in A(22,17).
"""

import itertools
import random
from math import comb, perm


def neighbors(vertex, alphabet_size):
    """Yield the arrangement-graph neighbours of ``vertex``."""
    for position in range(len(vertex)):
        for symbol in range(alphabet_size):
            if symbol not in vertex:
                yield vertex[:position] + (symbol,) + vertex[position + 1 :]


def components(vertices, alphabet_size):
    """Return the connected components of the induced subgraph."""
    remaining = set(vertices)
    result = []
    while remaining:
        start = remaining.pop()
        stack = [start]
        component = {start}
        while stack:
            vertex = stack.pop()
            for neighbor in neighbors(vertex, alphabet_size):
                if neighbor in remaining:
                    remaining.remove(neighbor)
                    component.add(neighbor)
                    stack.append(neighbor)
        result.append(component)
    return result


def cut(vertices, alphabet_size):
    """Return the external vertex boundary of ``vertices``."""
    return {
        neighbor for vertex in vertices for neighbor in neighbors(vertex, alphabet_size)
    } - vertices


def full_star(alphabet_size, width):
    """Return the centre and all radius-one leaves."""
    center = tuple(range(width))
    return {center, *neighbors(center, alphabet_size)}


def far_stratum(vertices, width):
    """Return the vertices differing from the centre in every coordinate."""
    return {
        vertex
        for vertex in vertices
        if all(vertex[position] != position for position in range(width))
    }


def check_cell(alphabet_size, width):
    """Check one ``A(n,k)`` cell; return the number of partial-star trials."""
    vertices = list(itertools.permutations(range(alphabet_size), width))
    center = tuple(range(width))
    leaves = list(neighbors(center, alphabet_size))
    overhang = alphabet_size - width
    star = full_star(alphabet_size, width)
    boundary = cut(star, alphabet_size)
    component_sizes = sorted(
        len(component)
        for component in components(set(vertices) - boundary, alphabet_size)
    )

    if width >= 3:
        expected_components = sorted(
            [width * overhang + 1, len(vertices) - len(boundary) - width * overhang - 1]
        )
        assert len(boundary) == comb(width, 2) * overhang * (overhang + 1), (
            alphabet_size,
            width,
            len(boundary),
        )
        assert component_sizes == expected_components, (
            alphabet_size,
            width,
            component_sizes,
        )
        assert len(components(far_stratum(vertices, width), alphabet_size)) == 1, (
            "far stratum disconnected",
            alphabet_size,
            width,
        )

    random.seed(1)
    subsets = [[], leaves[:1], leaves[1:]]
    subsets += [
        random.sample(leaves, random.randint(0, len(leaves))) for _ in range(25)
    ]

    trials = 0
    failures = []
    for selected in subsets:
        partial = {center, *selected}
        partial_boundary = cut(partial, alphabet_size)
        partial_components = components(set(vertices) - partial_boundary, alphabet_size)
        valid = (
            len(partial_components) == 2
            and any(component == partial for component in partial_components)
            and min(map(len, partial_components)) >= len(partial)
        )
        if width >= 3:
            trials += 1
            if not valid:
                failures.append(
                    (
                        alphabet_size,
                        width,
                        len(partial),
                        sorted(map(len, partial_components)),
                    )
                )

    print(
        f"A({alphabet_size},{width}) |V|={len(vertices)} "
        f"|N(full)|={len(boundary)} comps(full)={component_sizes}"
    )
    return trials, failures


def check_rook_star():
    """Recount the 18-vertex Rook-Star in A(22,17)."""
    alphabet_size, width = 22, 17
    center = tuple(range(width))
    arm = [17] * 4 + [18] * 4 + [19] * 3 + [20] * 3 + [21] * 3
    vertices = {center} | {
        center[:position] + (arm[position],) + center[position + 1 :]
        for position in range(width)
    }
    boundary = cut(vertices, alphabet_size)
    roots = sum(
        len({vertex[:position] + vertex[position + 1 :] for vertex in vertices})
        for position in range(width)
    )
    defect = len(vertices) * width - roots
    excess = roots * (alphabet_size - width + 1) - len(vertices) * width - len(boundary)

    assert len(vertices) == 18
    assert len(boundary) == 1313
    assert defect == 17
    assert excess == 115
    print(
        "A(22,17) rook-star: "
        f"R {len(vertices)} |N| {len(boundary)} D {defect} X {excess}"
    )


def main():
    """Run the small-cell sweep and the Rook-Star recount."""
    cells = [
        (alphabet_size, width)
        for width in range(2, 8)
        for alphabet_size in range(width + 1, 12)
        if perm(alphabet_size, width) <= 60000
    ]
    total_trials = 0
    all_failures = []
    for alphabet_size, width in cells:
        trials, failures = check_cell(alphabet_size, width)
        total_trials += trials
        all_failures.extend(failures)

    print(f"partial-star trials k>=3: {total_trials} failures: {len(all_failures)}")
    if all_failures:
        print(all_failures[:5])
        return 1

    check_rook_star()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
