"""Count signatures and check that both banks test the same shared column."""

from itertools import product

from cvlab.life import highlife_rule, local_rule, step


def signature(height: int, word: int) -> tuple[int, ...]:
    return tuple(((word >> y) & 7).bit_count() for y in range(height))


def probe(side: int, y: int, requested: int) -> set[tuple[int, int]]:
    exterior = {(2 * side, j) for j in range(y - 1, y + 2 - requested)}
    if requested == 0:
        exterior.add((side, y))
    return exterior


def verify_ports(rule, height: int) -> None:
    for word in range(1 << (height + 2)):
        seam = {(0, y - 1) for y in range(height + 2) if word >> y & 1}
        counts = signature(height, word)
        for y, requested in product(range(height), range(4)):
            seed = seam | probe(-1, y, requested) | probe(1, y, requested)
            result = step(seed, rule=rule)
            assert ((-1, y) in result) == (counts[y] == requested)
            assert ((1, y) in result) == (counts[y] == requested)


if __name__ == "__main__":
    for rule in (local_rule, highlife_rule):
        for height in range(1, 6):
            verify_ports(rule, height)
    print("planar probes match all signatures on both banks through height five")
    for height in range(1, 11):
        patterns = 1 << (height + 2)
        classes = len({signature(height, word) for word in range(patterns)})
        residue_sizes = [len(range(residue, height + 2, 3)) for residue in range(3)]
        assert classes == patterns - sum(1 << size for size in residue_sizes) + 2
        bits = (classes - 1).bit_length()
        assert bits == (2 if height == 1 else height + 2)
        print(f"height {height}: {classes} classes, {bits} bits")
