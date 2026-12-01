"""Compare the shared-name solver and its point constraints with finite references."""

from dataclasses import dataclass
from itertools import product
from pathlib import Path
from subprocess import run

from cvlab.life import Cell, Pattern, Rule, highlife_rule, local_rule, step

REPO = Path(__file__).resolve().parents[1]
LOW: Pattern = frozenset((x, -2) for x in range(3))
UP: Pattern = frozenset((x, 2) for x in range(4))
GLYPHS = (frozenset(), LOW, UP, LOW | UP)
TIMES = (0, 1, 2, 22, 23, 24, 25, 26, 39, 40, 44)
type Pick = tuple[int, ...]
type Edge = tuple[int, int]
type Pin = tuple[int, int]
type Observation = tuple[int, Cell, bool]
type Layout = tuple[tuple[int | None, ...], ...]


@dataclass(frozen=True)
class Constraints:
    masks: tuple[int, ...]
    east: tuple[Edge, ...]
    north: tuple[Edge, ...]

    def allows(self, pick: Pick, high: bool) -> bool:
        if not all(self.masks[i] & (1 << glyph) for i, glyph in enumerate(pick)):
            return False
        horizontal_failure = (3, 3) if high else (2, 3)
        if any((pick[a], pick[b]) == horizontal_failure for a, b in self.east):
            return False
        return high or all((pick[a], pick[b]) != (3, 1) for a, b in self.north)


@dataclass(frozen=True)
class Scenario:
    layout: Layout
    pins: tuple[Pin, ...]
    reads: tuple[Observation, ...] = ()

    def constraints(self) -> Constraints:
        masks = [15] * 4
        for name, allowed in self.pins:
            masks[name] &= allowed
        east = []
        north = []
        for j, row in enumerate(self.layout):
            for i, a in enumerate(row):
                if a is None:
                    continue
                if i + 1 < len(row) and (b := row[i + 1]) is not None:
                    east.append((a, b))
                if j + 1 < len(self.layout) and (b := self.layout[j + 1][i]) is not None:
                    north.append((a, b))
        return Constraints(tuple(masks), tuple(east), tuple(north))

    def seed(self, pick: Pick, dx: int, dy: int) -> Pattern:
        return frozenset((x + i * dx, y + j * dy)
                         for j, row in enumerate(self.layout)
                         for i, name in enumerate(row) if name is not None for x, y in GLYPHS[pick[name]])


def graph(seed: int) -> Constraints:
    vertices = range(4)
    masks = tuple(((73 * seed + 27 * i + 31) % 257) // 7 % 16 for i in vertices)
    east = tuple((i, j) for i, j in product(vertices, repeat=2)
                 if (17 * seed + 11 * i + 23 * j) % 7 <= 2)
    north = tuple((i, j) for i, j in product(vertices, repeat=2)
                  if (29 * seed + 19 * i + 7 * j) % 11 <= 2)
    return Constraints(masks, east, east[:seed % 2] + north)


def scenarios(high: bool, dx: int) -> list[Scenario]:
    def conjunction(last: int, allowed: int) -> Scenario:
        return Scenario(((0, 1, None, None, None), (None, None, None, None, 2),
                         (None, None, None, None, last)),
                        ((0, 14), (0, allowed), (1, 8), (2, 8), (3, 6)))

    reads = ((0, (0, 2), False), (10**15 + 3, (2 * dx - 2, 4), True)) if high else (
        (2, (1, 0), True), (10**15 + 10, (2 * dx, -2), True))
    shared = ((0, None, 0),)
    split = ((0, None, 1),)
    return [
        conjunction(0, 14), conjunction(0, 6), conjunction(3, 6),
        Scenario(shared, (), reads), Scenario(split, (), reads),
        Scenario(shared, (), reads[:1]), Scenario(shared, (), reads[1:]),
        Scenario(((0, 0),), ((0, 8),)),
        Scenario(shared, (), ((10**15 + 3, (-510, -811), True),)),
    ]


@dataclass
class Orbit:
    frames: list[Pattern]
    repeat_at: int

    def at(self, t: int) -> Pattern:
        if t < len(self.frames):
            return self.frames[t]
        return self.frames[self.repeat_at + (t - self.repeat_at) % (len(self.frames) - self.repeat_at)]


def orbit(seed: Pattern, rule: Rule) -> Orbit:
    found = {}
    frames = []
    state = seed
    while state not in found:
        assert len(frames) < 100
        found[state] = len(frames)
        frames.append(state)
        state = step(state, rule=rule)
    return Orbit(frames, found[state])


def parse(line: str) -> Pick | None:
    return None if line == "none" else tuple(map(int, line))


def main() -> None:
    result = run(["lake", "env", "lean", "--run", "experiments/delayed_block_named.lean"],
                 cwd=REPO, capture_output=True, text=True)
    if result.returncode:
        raise SystemExit(result.stdout + result.stderr)
    output = iter(result.stdout.splitlines())
    assert next(output) == "4096 0"
    options = tuple(product(range(4), repeat=4))
    windows = cells = reads = 0
    for high, rule, dx, dy in ((False, local_rule, 11, 12), (True, highlife_rule, 13, 11)):
        for seed in range(128):
            observed = parse(next(output))
            candidates = [p for p in options if graph(seed).allows(p, high)]
            assert (observed is not None) == bool(candidates), (high, seed, observed)
            if observed is not None:
                assert observed in candidates
                assert all((value == 3) == all(p[i] == 3 for p in candidates)
                           for i, value in enumerate(observed))
        sites = list(product(range(-4, 4 * dx + 5), range(-5, 2 * dy + 7)))
        for scenario in scenarios(high, dx):
            observed = parse(next(output))
            legal = scenario.constraints()
            valid = set()
            for pick in options:
                if legal.allows(pick, high):
                    reference = orbit(scenario.seed(pick, dx, dy), rule) if scenario.reads else None
                    if reference is None or all((site in reference.at(t)) == bit
                                                for t, site, bit in scenario.reads):
                        valid.add(pick)
            assert (observed is not None) == bool(valid), (high, scenario)
            if observed is not None:
                assert observed in valid
                reference = orbit(scenario.seed(observed, dx, dy), rule)
                for t in TIMES:
                    reached = reference.at(t)
                    assert next(output) == "".join("1" if p in reached else "0" for p in sites)
                    windows += 1
                    cells += len(sites)
                assert next(output) == "".join("1" if bit else "0" for _, _, bit in scenario.reads)
                reads += len(scenario.reads)
    assert next(output, None) is None
    print(f"256 graph instances, 18 named physical problems, {reads} requested reads, "
          f"{windows} windows and {cells} cells agree")
    print("4096 names entered the worklist once on the propagation chain")


if __name__ == "__main__":
    main()
