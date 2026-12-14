"""Cross-check the Lean support gate against direct integer normals and full-plane evolution.

Use the standard library and CVLab's sparse Moore stepper. Pipe the output
of 'lake env lean --run experiments/planar_support.lean' here with PYTHONPATH=src.
This is a finite regression; the arbitrary-precision statements live in Lean.
"""
import ast
import itertools
import sys

from cvlab.life import highlife_rule, local_rule, step


def limit(p, q, t):
    # Explicit pieces, not the Lean max/min implementation.
    assert 0 <= p <= q
    if 2 * p <= q:
        return (q - p) * t
    if 3 * p <= 2 * q:
        return p * t
    return (2 * q - p) * (t // 2) + p * (t % 2)


def direct_normals(n, t):
    for u in range(-n, n + 1):
        for v in range(-n, n + 1):
            p, q = sorted((abs(u), abs(v)))
            yield u, v, limit(p, q, t)


def exact_small():
    """Enumerate every subset in the backward square strictly beyond
    the proposed one/two-step support line. Also test attainment."""
    subsets = witnesses = 0
    for q in range(13):
        for p in range(q + 1):
            for t in (1, 2):
                b = limit(p, q, t)
                slots = [(x, y) for x, y in itertools.product(range(-t, t + 1), repeat=2)
                         if p * x + q * y > b]
                if 2 * p <= q:
                    witness = [(i, t) for i in range(-t, t + 1)]
                elif t == 1:
                    witness = [(1, 0), (0, 1), (1, 1)]
                else:
                    witness = [(1, 2), (2, 1), (1, 1), (-1, 2), (2, 0)]
                assert min(p*x + q*y for x, y in witness) == b
                for rule in (local_rule, highlife_rule):
                    for mask in range(1 << len(slots)):
                        a = [z for i, z in enumerate(slots) if mask >> i & 1]
                        for _ in range(t):
                            a = step(a, rule=rule)
                        assert (0, 0) not in a
                        subsets += 1
                    a = witness
                    for _ in range(t):
                        a = step(a, rule=rule)
                    assert (0, 0) in a
                    witnesses += 1
    return subsets, witnesses


def check_sharpness():
    """For odd ages the bad pair can fool every smaller normal, not
    only a short list of fixed angles."""
    count = 0
    for k in range(1, 21):
        t = 2*k + 1
        failed = []
        for u, v, b in direct_normals(3*k + 1, t):
            if min(-k*u + t*v, t*u + (1-k)*v) > b:
                failed.append((u, v))
            count += 1
        assert failed == [(3*k, 3*k + 1)]
    return count


def compare(lines):
    normals = [list(direct_normals(20, t)) for t in range(14)]
    count = reject = alive = 0
    for i in range(16):
        tag, index, raw = next(lines).split(maxsplit=2)
        assert tag == "soup" and int(index) == i
        initial = frozenset(ast.literal_eval(raw))
        assert (-500, 431) in initial
        life = high = initial
        for t in range(14):
            tag, age, raw = next(lines).split(maxsplit=2)
            assert tag == "test" and int(age) == t
            queries = [(x, y, b) for x, (y, b) in ast.literal_eval(raw)]
            assert len(queries) == 15 and {q[2] for q in queries} <= {0, 1}
            for x, y, bit in queries:
                offsets = [(a-x, b-y) for a, b in initial if max(abs(a-x), abs(b-y)) <= t]
                direct = all(any(u*i + v*j <= bound for i, j in offsets)
                             for u, v, bound in normals[t])
                assert direct == bool(bit), (i, x, y, t)
                count += 1
                reject += not bit
                for current in (life, high):
                    if (x, y) in current:
                        assert bit
                        alive += 1
            life = step(life, rule=local_rule)
            high = step(high, rule=highlife_rule)
    assert next(lines).strip() == "checked" and not "".join(lines).strip()
    assert reject and alive and count - reject > 0
    return count, reject, alive


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python -O; assertions are checks.")
    subsets, witnesses = exact_small()
    sharp = check_sharpness()
    count, reject, alive = compare(iter(sys.stdin))
    print(f"one/two ticks: {subsets} impossible-region subsets, {witnesses} witnesses")
    print(f"odd corner: {sharp} signed normals over 20 pairs")
    print(f"gate: {count} queries, {reject} rejected, {2*count} direct cell checks, {alive} live")
