"""Independent infinite-plane audit for CVLab.PlanarIndex.

Reads Lean-emitted gridPoints/probePoints cases from stdin (or generates
additional random multi-lane checks) and verifies every seam readout via
independent Life / HighLife simulation from `cvlab.life`.
"""

import random
import sys
from cvlab.life import highlife_rule, local_rule, step


def parse_points(raw: str) -> set[tuple[int, int]]:
    raw = raw.strip()
    if not raw:
        return set()
    pts: set[tuple[int, int]] = set()
    for token in raw.split(";"):
        x_s, y_s = token.split(",")
        pts.add((int(x_s), int(y_s)))
    return pts


def evolve_plane(cells: set[tuple[int, int]], steps: int, high: bool) -> set[tuple[int, int]]:
    rule = highlife_rule if high else local_rule
    cur = frozenset(cells)
    for _ in range(steps):
        cur = step(cur, rule=rule)
    return set(cur)


def main() -> None:
    lean_cases = 0
    for line in sys.stdin:
        line = line.strip()
        if not line or line.startswith("emitted "):
            continue
        if not line.startswith("case "):
            continue
        header, left_s, right_s = line.split("|")
        parts = header.strip().split()
        high = bool(int(parts[1]))
        H = int(parts[2])
        K = int(parts[3])
        j = int(parts[4])
        k = int(parts[5])
        t = int(parts[6])
        expected = bool(int(parts[7]))
        left = parse_points(left_s)
        right = parse_points(right_s)

        assert all(-24 * K <= x < 0 and 0 <= y < 16 * H for x, y in left), (
            f"Left support violated for H={H}, K={K}"
        )
        assert len(right) <= 19 and all(x >= 0 for x, y in right), (
            f"Right probe sparsity/support violated: len={len(right)}"
        )
        final = evolve_plane(left | right, t, high)
        observed = (0, 16 * j + 10) in final
        assert observed == expected, (
            f"Readout mismatch: high={high} H={H} K={K} j={j} k={k} t={t} "
            f"expected={expected} observed={observed}"
        )
        lean_cases += 1

    # Additional randomized infinite-plane audit across both rules
    rng = random.Random(20261214)
    data = [(0, 1), (0, 3), (1, 4), (2, 4), (3, 1), (3, 4), (4, 2), (4, 3), (4, 4)]
    latch = [
        [(0, 9), (0, 10), (1, 8), (1, 10), (2, 9)],
        [(0, 9), (0, 10), (1, 8), (1, 11), (2, 8), (2, 10), (3, 9)],
    ]
    clock = [
        [(8, 9), (8, 10), (8, 11), (9, 9), (9, 12), (10, 9), (11, 9), (12, 10), (12, 12)],
        [
            (8, 10), (9, 9), (9, 10), (9, 11), (10, 9), (10, 11),
            (10, 12), (11, 10), (11, 11), (11, 12), (12, 10), (12, 11),
        ],
    ]
    random_cases = 0
    for high in (False, True):
        dx0 = -5 if high else -8
        for _ in range(20):
            H = rng.randrange(1, 5)
            K = rng.randrange(1, 6)
            choices = {(j, k) for j in range(H) for k in range(K) if rng.randrange(2)}
            left = {
                (x + dx0 - 24 * k, y + 16 * j)
                for j, k in choices
                for x, y in data
            }
            aj = rng.randrange(H)
            ak = rng.randrange(K)
            right = (
                {(x, y + 16 * aj) for x, y in latch[int(high)]}
                | {(x + 24 * ak, y + 16 * aj) for x, y in clock[int(high)]}
            )
            t = 48 * K + rng.randrange(15)
            final = evolve_plane(left | right, t, high)
            assert ((0, 16 * aj + 10) in final) == ((aj, ak) in choices)
            random_cases += 1

    print(
        f"PlanarIndex audit passed: {lean_cases} Lean-emitted cases + "
        f"{random_cases} random multi-lane infinite-plane cases (Life & HighLife)."
    )


if __name__ == "__main__":
    main()
