"""Cross-check the tree completion codes and uncached flat-plane references."""

from itertools import product
from pathlib import Path
from subprocess import run

from cvlab.life import highlife_rule, local_rule
from delayed_block_named import Scenario, orbit

REPO = Path(__file__).resolve().parents[1]
PARENTS = ((), (0, 0, 0, 0), (0, 1, 2, 3), (0, 1, 1, 0), (0, 1, 1, 0, 4, 4))
TIMES = (0, 2, 25, 10**15 + 1)


def string(values) -> str:
    return "".join("1" if value else "0" for value in values)


def options(selected: str, u: int, v: int) -> tuple[int, ...]:
    if selected[u] == "1":
        return (1,)
    if selected[v] == "1":
        return (2,)
    return (1, 2)


def life_rows(edges: tuple[tuple[int, int], ...], n: int):
    motifs = [(n + j, u, None, None) for j, (u, _) in enumerate(edges)]
    motifs += [(v, None, n + j, None) for j, (_, v) in enumerate(edges)]
    motifs += [(i, None, None, None) for i in range(n)]
    return tuple(row for a, b, c, d in motifs for row in ((a, b), (c, d), (None, None)))


def main() -> None:
    result = run(["lake", "env", "lean", "--run", "experiments/delayed_block_tree.lean"],
                 cwd=REPO, capture_output=True, text=True)
    if result.returncode:
        raise SystemExit(result.stdout[-2000:] + result.stderr[:2400])
    lines = iter(result.stdout.splitlines())
    windows = cells = projected = full = 0

    for parents in PARENTS:
        assert next(lines) == ",".join(map(str, parents))
        n = len(parents) + 1
        edges = tuple((u, v) for v, u in enumerate(parents, start=1))
        visible = {"".join(pick) for pick in product("01", repeat=n)
                   if all(pick[u] != "1" or pick[v] != "1" for u, v in edges)}
        raw = {pick + string(glyph == 2 for glyph in extra)
               for pick in visible for extra in product(*(options(pick, u, v) for u, v in edges))}
        high_count, life_count = map(int, next(lines).split())
        assert high_count == len(visible)
        assert life_count == len(raw)
        projected += high_count
        full += life_count

        high_matrix = (*edges, *((i, None) for i in range(n)))
        life_matrix = life_rows(edges, n)
        high_layout, life_layout = Scenario(high_matrix, ()), Scenario(life_matrix, ())
        high_window = tuple(product(range(-5, 19), range(-5, 11 * len(high_matrix) + 7)))
        life_window = tuple(product(range(-5, 17), range(-5, 12 * len(life_matrix) + 7)))
        high_reps = tuple((1, 11 * (len(edges) + i)) for i in range(n))
        life_reps = tuple((1, 36 * (2 * len(edges) + i)) for i in range(n))

        for rank in range(high_count):
            direct, *values = next(lines)
            pick = "".join(values)
            assert pick in visible
            visible.remove(pick)
            assert direct == pick[0]
            extra = tuple(max(options(pick, u, v)) for u, v in edges)
            assert next(lines) == pick + string(glyph == 2 for glyph in extra)
            if rank in {0, high_count // 2, high_count - 1}:
                seed = tuple(3 * int(bit) for bit in pick)
                high_orbit = orbit(high_layout.seed(seed, 13, 11), highlife_rule)
                life_orbit = orbit(life_layout.seed(seed + extra, 11, 12), local_rule)
                assert string(p in high_orbit.at(2) for p in high_reps) == pick
                assert string(p in life_orbit.at(2) for p in life_reps) == pick
                for t in TIMES:
                    for replay, sites in ((high_orbit, high_window), (life_orbit, life_window)):
                        frame = replay.at(t)
                        assert next(lines) == string(p in frame for p in sites), (parents, rank, t)
                        windows += 1
                        cells += len(sites)
        assert not visible

        for rank in range(life_count):
            direct, *values = next(lines)
            seed_bits = "".join(values)
            assert seed_bits in raw, (parents, rank, seed_bits)
            raw.remove(seed_bits)
            assert direct == seed_bits[0]
            if rank in {0, life_count // 2, life_count - 1}:
                seed = tuple(3 * int(bit) for bit in seed_bits[:n])
                extra = tuple(1 + int(bit) for bit in seed_bits[n:])
                replay = orbit(life_layout.seed(seed + extra, 11, 12), local_rule)
                assert string(p in replay.at(2) for p in life_reps) == seed_bits[:n]
                for t in TIMES:
                    frame = replay.at(t)
                    assert next(lines) == string(p in frame for p in life_window), (parents, rank, t)
                    windows += 1
                    cells += len(life_window)
        assert not raw

    for radix in (2, 3):
        assert next(lines) == f"{(radix**4096).bit_length()} 1"
        assert next(lines) == "0011"
    assert next(lines) == "1 2 0 3"
    assert next(lines) == "0110"
    assert next(lines) == "10"
    assert next(lines) == "40000 1 20000"
    assert next(lines) == "1 10000"
    assert next(lines) == "8191 101"
    assert next(lines) == "16381 101"
    assert next(lines) == "01"
    assert next(lines) == "101"
    assert next(lines) == "1 37"
    assert next(lines, None) is None
    print(f"{projected} HighLife ranks, {projected} canonical Life ranks and {full} full Life ranks agree")
    print(f"{windows} physical windows and {cells} cells agree")
    print("4,096-edge star root reads from the ordinal alone agree on both sides of the threshold")
    print("The first free decoration of the star needs 2 visits and its child state needs 3")
    print("40,000 reads in distant slots use one cached name for each of two different ordinals")
    print("8,191-name binary tree final leaf agrees with full decode after 37 lookup visits")


if __name__ == "__main__":
    main()
