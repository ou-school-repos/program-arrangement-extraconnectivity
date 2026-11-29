#!/usr/bin/env python3
"""Mixed-integer vertex-boundary lower-bound model for arrangement graphs.

Usage: ./scripts/vertex_boundary_lp.py [n] [k] [max_volume]

The model uses continuous x_v for selected mass, continuous y_v for boundary
mass, and binary z_R for activation of each coordinate root (fiber) R:
    sum(x_v) = volume
    x_u + y_u <= 1
    x_u - x_v - y_v <= 0 for every directed edge (u, v)
    x_v <= z_R <= sum(x_u for u in R) for every v in R
    sum(x_v + y_v for v in R) >= (n - k + 1) * z_R
    0 <= x_v, y_v <= 1, z_R in {0, 1}
"""

from __future__ import annotations

import itertools
import sys


def arrangement_graph(
    n: int, k: int
) -> tuple[list[tuple[int, ...]], list[tuple[int, int]], list[list[int]]]:
    """Construct vertices, undirected edges, and coordinate fibers."""
    vertices = list(itertools.permutations(range(n), k))
    index = {vertex: vertex_id for vertex_id, vertex in enumerate(vertices)}
    edges: set[tuple[int, int]] = set()
    for vertex_id, vertex in enumerate(vertices):
        for position in range(k):
            for symbol in range(n):
                if symbol in vertex:
                    continue
                neighbor = list(vertex)
                neighbor[position] = symbol
                neighbor_id = index[tuple(neighbor)]
                edges.add((vertex_id, neighbor_id))
    roots: list[list[int]] = []
    for position in range(k):
        by_root: dict[tuple[int, ...], list[int]] = {}
        for vertex_id, vertex in enumerate(vertices):
            root = vertex[:position] + vertex[position + 1 :]
            by_root.setdefault(root, []).append(vertex_id)
        roots.extend(by_root.values())
    return vertices, sorted(edges), roots


def solve_profile(n: int, k: int, max_volume: int) -> list[float]:
    """Solve the fractional vertex-boundary LP for each requested volume."""
    if n < 1 or k < 1 or k > n:
        raise SystemExit("require n >= 1 and 1 <= k <= n")
    if max_volume < 0:
        raise SystemExit("require max_volume >= 0")
    max_vertices = 100_000
    vertex_count_bound = 1
    for i in range(k):
        factor = n - i
        if vertex_count_bound > max_vertices // factor:
            raise SystemExit(f"graph exceeds {max_vertices} vertices")
        vertex_count_bound *= factor
    if max_volume > vertex_count_bound:
        raise SystemExit(
            f"max_volume={max_volume} exceeds vertex count {vertex_count_bound}"
        )
    degree = k * (n - k)
    directed_edges = vertex_count_bound * degree
    roots_per_coordinate = vertex_count_bound // (n - k + 1)
    root_count_bound = k * roots_per_coordinate
    # LIL stores Python objects per nonzero and per row. Bound the estimated
    # matrix size before constructing the graph or allocating that matrix.
    slack = n - k
    estimated_nonzeros = (
        2 * vertex_count_bound
        + 6 * directed_edges
        + 2 * k * vertex_count_bound
        + (3 * slack + 5) * root_count_bound
    )
    if estimated_nonzeros > 1_000_000:
        raise SystemExit(
            "estimated LP matrix exceeds 1000000 nonzeros "
            f"({estimated_nonzeros}); reduce n or k"
        )
    try:
        # Keep SciPy optional so the rest of the repository does not require it.
        # pylint: disable=import-outside-toplevel
        import numpy as np
        from scipy.optimize import Bounds, LinearConstraint, milp
        from scipy.sparse import lil_matrix
    except ImportError as exc:
        raise SystemExit("requires numpy and scipy") from exc

    vertices, edges, roots = arrangement_graph(n, k)
    vertex_count = len(vertices)
    root_count = len(roots)
    z_offset = 2 * vertex_count
    variable_count = z_offset + root_count
    rows = vertex_count + 2 * len(edges) + k * vertex_count + 2 * root_count
    matrix = lil_matrix((rows, variable_count), dtype=float)
    upper = np.zeros(rows)
    row = 0

    # A selected vertex cannot simultaneously be external boundary.
    for vertex_id in range(vertex_count):
        matrix[row, vertex_id] = 1.0
        matrix[row, vertex_count + vertex_id] = 1.0
        upper[row] = 1.0
        row += 1

    # Every selected neighbor forces boundary mass at this vertex.
    for selected, boundary in edges:
        matrix[row, selected] = 1.0
        matrix[row, vertex_count + boundary] = -1.0
        matrix[row, boundary] = -1.0
        row += 1
        matrix[row, boundary] = 1.0
        matrix[row, vertex_count + selected] = -1.0
        matrix[row, selected] = -1.0
        row += 1

    # Fiber activation and the remaining-space boundary cut.  For integral
    # x, z is exactly the indicator that a root contains a selected vertex.
    m = n - k
    for root_id, root in enumerate(roots):
        z = z_offset + root_id
        for vertex_id in root:
            matrix[row, vertex_id] = 1.0
            matrix[row, z] = -1.0
            row += 1

        # z <= sum(x on root), preventing unused roots from activating.
        matrix[row, z] = 1.0
        for vertex_id in root:
            matrix[row, vertex_id] = -1.0
        upper[row] = 0.0
        row += 1

        # sum_R(x+y) >= (m+1)z.
        matrix[row, z] = m + 1
        for vertex_id in root:
            matrix[row, vertex_id] = -1.0
            matrix[row, vertex_count + vertex_id] = -1.0
        upper[row] = 0.0
        row += 1

    objective = np.zeros(variable_count)
    objective[vertex_count:z_offset] = 1.0
    equality = np.zeros((1, variable_count))
    equality[0, :vertex_count] = 1.0
    integrality = np.zeros(variable_count, dtype=np.uint8)
    integrality[z_offset:] = 1
    variable_bounds = Bounds(np.zeros(variable_count), np.ones(variable_count))
    inequalities = LinearConstraint(matrix.tocsr(), -np.inf, upper)
    profile = []
    for volume in range(max_volume + 1):
        equality_constraint = LinearConstraint(equality, float(volume), float(volume))
        result = milp(  # type: ignore[call-overload]
            objective,
            integrality=integrality,
            bounds=variable_bounds,
            constraints=[inequalities, equality_constraint],
            # Do not let a hard instance hang indefinitely; report it instead.
            options={"time_limit": 60.0},
        )
        if not result.success:
            raise RuntimeError(f"volume {volume}: {result.message}")
        profile.append(float(result.fun))
    return profile


def main() -> int:
    """Parse command-line arguments and print the LP profile."""
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    k = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    max_volume = int(sys.argv[3]) if len(sys.argv) > 3 else 6
    profile = solve_profile(n, k, max_volume)

    print(f"A({n},{k}) mixed-integer-root boundary lower-bound model")
    print("lower-bound-profile=" + ",".join(f"{value:.9f}" for value in profile))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
