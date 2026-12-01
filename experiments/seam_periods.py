"""Check periodic seam composition against finite cyclic columns."""

from collections import Counter, deque
from random import Random

from seam_count_transfer import join, segment


def shortest_cycle(table: tuple[int, ...]) -> int | None:
    power = table
    for length in range(1, 5):
        if any(row >> state & 1 for state, row in enumerate(power)):
            return length
        power = join(table, power)
    return None


def brute_cycles(allowed: list[int]) -> int | None:
    for copies in range(1, 4):
        length = copies * len(allowed)
        for word in range(1 << length):
            full = [
                sum((word >> ((i + d) % length)) & 1 for d in range(3))
                for i in range(length)
            ]
            if all(allowed[i % len(allowed)] >> count & 1 for i, count in enumerate(full)):
                return copies
    return None


def compare_samples() -> None:
    rng = Random(258)
    for period in range(1, 5):
        for _ in range(24):
            allowed = [rng.randrange(16) for _ in range(period)]
            assert shortest_cycle(segment(allowed)) == brute_cycles(allowed)
    assert shortest_cycle(segment([2])) == 3
    assert shortest_cycle(segment([6])) == 2
    print("96 periodic constraints agree with direct Boolean cyclic columns")


def enumerate_closure() -> None:
    identity = segment([])
    elementary = [segment([allowed]) for allowed in range(16)]
    seen = {identity}
    queue = deque([identity])
    while queue:
        previous = queue.popleft()
        for suffix in elementary:
            new = join(previous, suffix)
            if new not in seen:
                seen.add(new)
                queue.append(new)
    classes = Counter(shortest_cycle(table) for table in seen)
    assert classes == {None: 543, 1: 56187, 2: 2830, 3: 132}
    print(f"{len(seen)} reachable four-state tables. Shortest-cycle frequencies {dict(classes)}")


if __name__ == "__main__":
    compare_samples()
    enumerate_closure()
