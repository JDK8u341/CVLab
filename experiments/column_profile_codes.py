"""Check blank-west profile counts, reconstruction, and physical readout."""

from itertools import product
from random import Random

from cvlab.life import Rule, highlife_rule, local_rule, step

type Word = tuple[bool, ...]


def tables(height: int, radius: int) -> tuple[list[int], list[int]]:
    free = [1]
    running = [1]
    for n in range(height):
        running.append(running[n] + free[max(0, n - 2 * radius)])
        free.append(free[n] + running[n])
    return free, running


def legal(word: Word, radius: int) -> bool:
    ones = [i for i, value in enumerate(word) if value]
    return all(b == a + 1 or b - a >= 2 * radius + 2 for a, b in zip(ones, ones[1:]))


def restore(word: Word, radius: int) -> Word:
    return tuple(any(word[max(0, j - 2 * radius):min(len(word), j + 1)])
                 for j in range(len(word) + 2 * radius))


def erode(inputs: Word, radius: int) -> Word:
    return tuple(all(inputs[i:i + 2 * radius + 1]) for i in range(len(inputs) - 2 * radius))


def count_at(free: list[int], running: list[int], n: int, gap: int | None, radius: int) -> int:
    if gap is None:
        return free[n]
    if gap == 0:
        return running[n]
    return free[max(0, n - max(0, 2 * radius + 1 - gap))]


def encode(word: Word, radius: int, free: list[int], running: list[int]) -> int:
    code = 0
    gap = None
    for i, value in enumerate(word):
        step_gap = None if gap is None else gap + 1
        if value:
            code += count_at(free, running, len(word) - i - 1, step_gap, radius)
            gap = 0
        else:
            gap = step_gap
    return code


def decode(code: int, height: int, radius: int, free: list[int], running: list[int]) -> Word:
    word = []
    gap = None
    for n in reversed(range(height)):
        step_gap = None if gap is None else gap + 1
        threshold = count_at(free, running, n, step_gap, radius)
        if code < threshold:
            word.append(False)
            gap = step_gap
        else:
            word.append(True)
            code -= threshold
            gap = 0
    assert code == 0
    return tuple(word)


def physical(rule: Rule, inputs: Word, radius: int, west: int = 0, origin: int = 0,
             extra_cells: set[tuple[int, int]] | None = None) -> Word:
    plane = {(west, origin + i - radius) for i, value in enumerate(inputs) if value}
    if extra_cells:
        plane |= extra_cells
    for _ in range(radius):
        plane = step(plane, rule=rule)
    return tuple((west + radius, origin + i) in plane for i in range(len(inputs) - 2 * radius))


def verify(rule: Rule) -> int:
    checked = 0
    for height, radius in ((0, 0), (0, 1), (5, 0), (3, 1), (6, 1), (5, 2), (3, 3), (1, 4)):
        free, running = tables(height, radius)
        observed = set()
        for inputs in product((False, True), repeat=height + 2 * radius):
            word = physical(rule, inputs, radius)
            assert word == erode(inputs, radius) and legal(word, radius)
            observed.add(word)
            checked += 1
        assert observed == {word for word in product((False, True), repeat=height) if legal(word, radius)}
        assert len(observed) == free[height]
        for code in range(free[height]):
            word = decode(code, height, radius, free, running)
            assert word in observed
            assert encode(word, radius, free, running) == code
            assert physical(rule, restore(word, radius), radius) == word

    rng = Random(2242)
    for _ in range(32):
        height = rng.randrange(1, 8)
        radius = rng.randrange(1, 6)
        west, origin = (rng.randrange(-10, 11) for _ in range(2))
        inputs = tuple(bool(rng.randrange(2)) for _ in range(height + 2 * radius))
        outside = {(west - 1, origin + i) for i in range(-radius, height + radius)}
        outside |= {(west + 2 * radius + 1, origin + i) for i in range(-radius, height + radius)}
        outside |= {(west + 1, origin - radius - 1), (west + 1, origin + height + radius)}
        assert physical(rule, inputs, radius, west, origin, outside) == erode(inputs, radius)

    blank = (False, False, False)
    pulse = (False, True, False)
    east_pair = {(0, -1), (0, 1)}
    assert physical(rule, blank, 1, -1) == physical(rule, pulse, 1, -1) == (False,)
    assert physical(rule, blank, 1, -1, extra_cells=east_pair) == (False,)
    assert physical(rule, pulse, 1, -1, extra_cells=east_pair) == (True,)

    first = (True, False, False, False, False)
    second = (True, True, False, False, False)
    for east in product((False, True), repeat=5):
        cells = {(1, y - 2) for y, value in enumerate(east) if value}
        assert physical(rule, first, 2, extra_cells=cells) == physical(rule, second, 2, extra_cells=cells)
    separator = {(1, -1), (1, 1), (2, -1)}
    assert physical(rule, first, 2, extra_cells=separator) == (True,)
    assert physical(rule, second, 2, extra_cells=separator) == (False,)
    return checked


if __name__ == "__main__":
    rng = Random(716)
    for height, radius in ((12, 6), (150, 20), (200, 3)):
        free, running = tables(height, radius)
        for _ in range(48):
            code = rng.randrange(free[height])
            word = decode(code, height, radius, free, running)
            assert legal(word, radius) and erode(restore(word, radius), radius) == word
            assert encode(word, radius, free, running) == code
    assert tables(12, 6)[0][12] == 79
    for rule in (local_rule, highlife_rule):
        checked = verify(rule)
        print(f"{rule.__name__}: {checked} finite single-column inputs, 32 local-clearance cases, "
              "and two common-continuation separators")
