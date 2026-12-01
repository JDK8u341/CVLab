"""Classify the two-step readout using only five-row column windows."""

from collections import deque

from cvlab.life import Rule, highlife_rule, local_rule, step


def response(rule: Rule, west: int, east: int) -> bool:
    seed = {(x, y - 2) for x, column in enumerate((west, east))
            for y in range(5) if column >> y & 1}
    return (2, 0) in step(step(seed, rule=rule), rule=rule)


def partition(rule: Rule) -> tuple[list[int], list[int]]:
    responses = [sum(response(rule, west, east) << east for east in range(32))
                 for west in range(32)]
    values = list(dict.fromkeys(responses))
    return [values.index(answer) for answer in responses], values


def machine(labels: list[int]) -> dict[int, list[int]]:
    alphabet = max(labels) + 1
    start = (1 << 16) - 1
    pending = deque((start, 0))
    transitions = {}
    while pending:
        mask = pending.popleft()
        if mask in transitions:
            continue
        choices = [0] * alphabet
        for word, label in enumerate(labels):
            if mask >> (word % 16) & 1:
                choices[label] |= 1 << (word // 2)
        transitions[mask] = choices
        pending.extend(choices)
    return transitions


def count_rows(transitions: dict[int, list[int]], height: int) -> list[int]:
    start = (1 << 16) - 1
    final = {state: int(state != 0) for state in transitions}
    counts = [final[start]]
    for _ in range(height):
        final = {state: sum(final[target] for target in choices)
                 for state, choices in transitions.items()}
        counts.append(final[start])
    return counts


def follower_classes(transitions: dict[int, list[int]]) -> int:
    classes = {state: int(state != 0) for state in transitions}
    while True:
        signatures = {}
        refined = {}
        for state, choices in transitions.items():
            key = (classes[state], *(classes[target] for target in choices))
            refined[state] = signatures.setdefault(key, len(signatures))
        if len(signatures) == len(set(classes.values())):
            return len(signatures)
        classes = refined


def as_anf(values: list[int]) -> set[int]:
    """Return support masks of nonzero monomials in a five-variable truth table."""
    coefficients = values.copy()
    for offset in (1, 2, 4, 8, 16):
        for mask in range(32):
            if mask & offset:
                coefficients[mask] ^= coefficients[mask ^ offset]
    return {mask for mask, value in enumerate(coefficients) if value}


def monomial_order(mask: int) -> tuple[int, int]:
    return mask & -mask, mask


def reduced_basis(vectors: list[set[int]]) -> list[set[int]]:
    # Pivots involving the first variable precede every pivot that can survive a shift.
    pivots: dict[int, set[int]] = {}
    for original in vectors:
        vector = original.copy()
        while vector:
            leading = min(vector, key=monomial_order)
            if leading not in pivots:
                pivots[leading] = vector
                break
            vector ^= pivots[leading]
    order = sorted(pivots, key=monomial_order)
    for index in range(len(order) - 1, -1, -1):
        leading = order[index]
        for previous in order[:index]:
            if leading in pivots[previous]:
                pivots[previous] ^= pivots[leading]
    return [pivots[leading] for leading in order]


def affine_readout_ranks(labels: list[int], responses: list[int], height: int) -> list[int]:
    # Drop the constant coefficient, since affine decoders can add constants freely.
    probes = [as_anf([responses[label] >> east & 1 for label in labels]) - {0}
              for east in range(32)]
    active: list[set[int]] = []
    expired_dimension = 0
    ranks = []
    for row in range(height):
        combined = reduced_basis(active + probes)
        active = [{mask >> 1 for mask in vector} for vector in combined
                  if all(mask & 1 == 0 for mask in vector)]
        expired_dimension += len(combined) - len(active)
        ranks.append(expired_dimension + len(active))
        # After two rows the same eight boundary vectors suffice at every cut.
        frontier = [sum(1 << mask for mask in vector) for vector in active]
        expected = ([104, 128, 10304, 32768, 5460, 16384] if row == 0 else
                    [258, 5160, 128, 15360, 32768, 276, 5184, 16384])
        assert frontier == expected
    return ranks


def shared_east_blank(rule: Rule) -> set[int]:
    observations = set()
    for east in range(128):
        seed = {(1, y - 2) for y in range(7) if east >> y & 1}
        result = step(step(seed, rule=rule), rule=rule)
        observations.add(sum(((2, row) in result) << row for row in range(3)))
    return observations


if __name__ == "__main__":
    labels, responses = partition(local_rule)
    assert (labels, responses) == partition(highlife_rule)
    assert len(responses) == 22
    probes = sum(1 << word for word in (6, 7, 9, 14, 15, 23, 30))
    assert len({value & probes for value in responses}) == 22
    transitions = machine(labels)
    assert len(transitions) == follower_classes(transitions) == 30
    counts = count_rows(transitions, 200)
    assert counts[:13] == [1, 22, 54, 114, 238, 490, 994, 2010, 4050, 8130, 16306, 32674, 65410]
    for height, count in enumerate(counts[1:], start=1):
        assert (count - 1).bit_length() == height + 4
    deficits = [(1 << (h + 4)) - count for h, count in enumerate(counts)]
    assert all(deficits[h + 3] == 2 * deficits[h] + 2 for h in range(2, len(deficits) - 3))
    for rule in (local_rule, highlife_rule):
        assert shared_east_blank(rule) == set(range(7))
    print("Life and HighLife agree on all 1,024 local input pairs per rule")
    print("With a blank west, a shared east realizes each three-row output except 111")
    print(f"{len(responses)} response classes, {len(transitions)} reachable follower classes including rejection")
    print("Profiles at heights 0–12:", counts[:13])
    ranks = affine_readout_ranks(labels, responses, 200)
    assert ranks[0] == 20
    assert all(rank == 14 * height + 8 for height, rank in enumerate(ranks[1:], start=2))
    print("Experimental affine readout rank over GF(2) at heights 1–12:", ranks[:12])
