"""Reproduce the two-tick truth tables at the fastest diagonal front."""

from itertools import product

from cvlab.life import Pattern, Rule, highlife_rule, local_rule
from glider_routing import evolve

OFFSETS = tuple((x, y) for x, y in product(range(-2, 3), repeat=2) if x + y <= -1)


def two_step_read(seed: Pattern, rule: Rule) -> bool:
    return (0, 0) in evolve(seed, rule, 2)


def truth_table(rule: Rule) -> list[bool]:
    return [two_step_read(frozenset(site for bit, site in enumerate(OFFSETS) if mask & (1 << bit)), rule)
            for mask in range(1 << len(OFFSETS))]


def anf_terms(table: list[bool]) -> list[int]:
    coefficients = table[:]
    for bit in range(len(OFFSETS)):
        for mask in range(len(coefficients)):
            if mask & (1 << bit):
                coefficients[mask] ^= coefficients[mask ^ (1 << bit)]
    return [mask for mask, coefficient in enumerate(coefficients) if coefficient]


def main() -> None:
    shallow = frozenset({(-2, 0), (-2, 1), (-1, 0)})
    deeper = shallow | {(-2, -2)}
    tables = []
    for rule in (local_rule, highlife_rule):
        table = truth_table(rule)
        terms = anf_terms(table)
        degree = max(term.bit_count() for term in terms)
        assert degree == len(OFFSETS)
        assert not two_step_read(shallow, rule) and two_step_read(deeper, rule)
        print(f"{rule.__name__}: {sum(table)} births, {len(terms)} ANF terms, degree {degree}")
        tables.append(table)
    count = sum(life != high for life, high in zip(*tables))
    assert count == 26
    print(f"rule differences: {count} of {len(tables[0])} local inputs")


if __name__ == "__main__":
    main()
