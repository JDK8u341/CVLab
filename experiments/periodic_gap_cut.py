"""Exhaustive bounded experiments for the two deepest HighLife cut checks."""

from functools import cache


@cache
def legal_words(width: int) -> tuple[int, ...]:
    def visit(position: int, gap: int, word: int):
        if position == width:
            yield word
        else:
            yield from visit(position + 1, min(gap + 1, 3), word)
            if gap in (0, 3):
                yield from visit(position + 1, 0, word | (1 << position))

    return tuple(visit(0, 3, 0))


def packed_inputs(left_width: int, right_width: int) -> tuple[list[int], int]:
    left, right = legal_words(left_width), legal_words(right_width)
    block = 1 << (len(left) - 1).bit_length()
    lane_count = block * len(right)
    bytes_per_block = block // 8

    def repeat(word: int) -> int:
        raw = word.to_bytes(bytes_per_block, "little")
        return int.from_bytes(raw * len(right), "little")

    def right_column(i: int) -> int:
        raw = b"".join((b"\xff" if word >> i & 1 else b"\0") * bytes_per_block for word in right)
        return int.from_bytes(raw, "little")

    return ([
        repeat(sum(((word >> i) & 1) << rank for rank, word in enumerate(left)))
        for i in range(left_width)
    ] + [0, 0, 0] + [right_column(i) for i in range(right_width)]), lane_count


def life_like(center: int, neighbors: tuple[int, ...], six_birth: bool) -> int:
    ones = twos = fours = 0
    for active in neighbors:
        carry = active & ones
        fours ^= carry & twos
        twos ^= carry
        ones ^= active
    living = (ones | center) & twos & ~fours
    if six_birth:
        living |= ~center & ~ones & twos & fours
    return living


def update(
    left: tuple[int, ...], middle: tuple[int, ...], right: tuple[int, ...], high: bool = True
) -> tuple[int, ...]:
    def inner(i: int) -> int:
        return life_like(middle[i - 1], (
            left[i - 2], middle[i - 2], right[i - 2], left[i - 1], right[i - 1],
            left[i], middle[i], right[i],
        ), high)

    return (
        left[0] & middle[0] & right[0],
        life_like(middle[0], (left[0], right[0], left[1], middle[1], right[1]), False),
        *(inner(i) for i in range(2, len(middle))),
    )


def check_cut_layer(age: int, depth: int, width: int, start: int = 0) -> tuple[int, int]:
    time = age - 1
    left, right = time - 1 - start, time + start + width - 2
    seed, lanes = packed_inputs(left, right)
    columns = [(bit, bit, bit) + (0,) * (depth - 2) for bit in seed]
    for _ in range(time):
        columns = [update(l, m, r) for l, m, r in zip(columns, columns[1:], columns[2:])]
    assert len(columns) == width
    assert all(column[depth] == 0 for column in columns)
    return len(legal_words(left)) * len(legal_words(right)), lanes


def check_ninth_live_edge(high: bool) -> tuple[int, int]:
    words = legal_words(14)
    lanes = (1 << len(words)) - 1
    prefixes = [sum(((word >> i) & 1) << rank for rank, word in enumerate(words))
                for i in range(14)]
    initial = prefixes + [0, 0, 0] + [lanes] * 32
    band = [(mask, mask, mask, 0, 0, 0, 0, 0, 0) for mask in initial]
    for _ in range(16):
        band = [update(l, m, r, high) for l, m, r in zip(band, band[1:], band[2:])]
    assert len(band) == 17
    assert all(col[8] in (0, lanes) for col in band)
    return len(words), 17


if __name__ == "__main__":
    for age, depth, width in ((16, 7, 2), (17, 8, 1)):
        pairs, lanes = check_cut_layer(age, depth, width)
        print(f"Generation {age}, line {depth + 1}: {pairs} legal input pairs, {lanes} packed lanes, all blank")
    pairs, lanes = check_cut_layer(16, 7, 1, start=1)
    print(f"Generation 16, neighbor only: {pairs} legal input pairs, {lanes} packed lanes, all blank")
    for high in (False, True):
        words, outputs = check_ninth_live_edge(high)
        print(f"{'HighLife' if high else 'Life'} generation 17: {outputs} edge reads agreed over {words} exterior words")
