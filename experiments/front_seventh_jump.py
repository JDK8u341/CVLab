"""Independent full-plane check of the executable Lean point reader.

Pipe the output of `lake env lean --run experiments/front_seventh_jump.lean oracle`
into this script with PYTHONPATH=src. The oracle evaluates every row and
every generation, not the moving front, interval formula or 800-bit table.
"""

import ast
import sys

from cvlab.life import highlife_rule, local_rule, step


def evolve(rows, high):
    """One Python integer per y-coordinate. Grow by two rows each step."""
    pad = [0, 0, *rows, 0, 0]
    out = []
    for a, b, c in zip(pad, pad[1:], pad[2:]):
        one = two = four = 0
        for mask in (a << 1, a, a >> 1, b << 1, b >> 1, c << 1, c, c >> 1):
            # A count of 8 wraps to 0. Neither count is live in either rule.
            four ^= two & one & mask
            two ^= one & mask
            one ^= mask
        lit = two & ~four & (one | b)
        if high:
            lit |= two & four & ~one & ~b
        out.append(lit)
    return out


def check_oracle(high):
    """Cross-check the bitboard stepper against raw Moore-neighbor counts."""
    cells = frozenset((x, 0) for x in range(32, 104) if x not in (35, 65, 66, 91))
    rows = [sum(1 << x for x, _ in cells)]
    for t in range(1, 26):
        cells = step(cells, rule=highlife_rule if high else local_rule)
        rows = evolve(rows, high)
        assert all(x >= 0 and -t <= y <= t for x, y in cells)
        assert sum(b.bit_count() for b in rows) == len(cells)
        assert all((rows[y + t] >> x) & 1 for x, y in cells)


def check_readings(lines):
    prefix, origin, count, raw = next(lines).split(maxsplit=3)
    assert prefix == "seed" and int(origin) < 0
    intervals = ast.literal_eval(raw)
    count = int(count)
    assert len(intervals) == 57 and count == 11541
    assert all(0 <= a <= b < count for a, b in intervals)
    assert all(b + 1 < c for (_, b), (c, _) in zip(intervals, intervals[1:]))
    records = {}
    early = {}
    done = False
    for line in lines:
        tag, rest = line.strip().split(maxsplit=1)
        if tag == "OK:":
            done = True
            continue
        rule, age, payload = rest.split(maxsplit=2)
        assert rule in ("true", "false")
        key = (rule == "true", int(age))
        if tag == "row":
            assert key not in records
            records[key] = ast.literal_eval(payload)
        else:
            assert tag == "early"
            x, bit = payload.split()
            assert bit in ("true", "false")
            early.setdefault(key, []).append((int(x), bit == "true"))
    ages = (77, 78, 79, 80, 155, 156, 157, 158)
    assert done and set(records) == {(h, t) for h in (False, True) for t in ages}
    assert set(early) == {(h, t) for h in (False, True) for t in (0, 1, 6, 12, 29, 76)}
    margin = max(ages) + 1
    initial = sum(((1 << (b - a + 1)) - 1) << (margin + a) for a, b in intervals)
    for high in (False, True):
        check_oracle(high)
        rows = [initial]
        hits = 0
        for t in range(max(ages) + 1):
            if t:
                rows = evolve(rows, high)
            # y=6-t is row number 6 measured from the current top y=-t.
            observed = (rows[6] if t >= 3 else 0) >> margin
            if (high, t) in early:
                points = early[high, t]
                assert len(points) == 7
                for x, bit in points:
                    assert bool(observed & (1 << x)) == bit, (high, t, x)
            if t not in ages:
                continue
            predicted = records[high, t]
            assert predicted == sorted(set(predicted))
            assert all(0 <= x < count for x in predicted)
            diff = observed ^ sum(1 << x for x in predicted)
            assert not diff, (high, t, "first mismatch", (diff & -diff).bit_length() - 1)
            hits += len(predicted)
            # Verify coverage, not just comparisons at positions known to light.
            widths = {b - a + 1 for a, b in intervals}
            assert all(2 * t + 1 - u - v in widths for u in range(10) for v in range(10))
        print(f"{'HighLife' if high else 'Life'}: {count*len(ages)} late positions "
              f"({hits} live), 42 early; all 400 table lanes covered twice.")


if __name__ == "__main__":
    check_readings(iter(sys.stdin))
