"""Exhaustively compare three encodings of one Life update."""

from itertools import product

from cvlab.algebra import (
    BIRTH_ANF_DEGREES,
    SURVIVAL_CORRECTION_ANF_DEGREES,
    local_rule_anf,
    local_rule_newton,
)
from cvlab.life import local_rule


def mobius_anf(table: list[bool]) -> set[int]:
    coefficients = table.copy()
    for bit in (1 << i for i in range(9)):
        for mask in range(len(coefficients)):
            if mask & bit:
                coefficients[mask] ^= coefficients[mask ^ bit]
    return {mask for mask, coefficient in enumerate(coefficients) if coefficient}


def main() -> None:
    table = []
    for alive, mask in product((False, True), range(256)):
        neighbors = mask.bit_count()
        direct = local_rule(alive, neighbors)
        if direct != local_rule_newton(alive, neighbors) or direct != local_rule_anf(alive, neighbors):
            raise AssertionError((alive, mask))
        table.append(direct)

    anf = mobius_anf(table)
    expected = {
        mask for mask in range(256) if mask.bit_count() in BIRTH_ANF_DEGREES
    } | {
        mask | 256 for mask in range(256)
        if mask.bit_count() in SURVIVAL_CORRECTION_ANF_DEGREES
    }
    if anf != expected:
        raise AssertionError("Möbius transform disagrees with symmetric ANF")

    print(f"Agreed on {len(table)} neighborhoods, of which {sum(table)} update to 1.")
    print("Newton basis: 13 terms over both center-state coefficients.")
    print(f"ANF: {len(anf)} square-free monomials, degree {max(m.bit_count() for m in anf)}.")
    print("Symmetric ANF: 6 groups of monomials.")


if __name__ == "__main__":
    main()
