"""Exact algebraic encodings of the Life rule for Boolean input."""

from math import comb

# Each entry indexes a symmetric sum of square-free neighbor monomials.
BIRTH_ANF_DEGREES = (3, 7)
SURVIVAL_CORRECTION_ANF_DEGREES = (2, 3, 6, 7)


def count_indicator(neighbors: int, target: int) -> int:
    """Evaluate the Newton form of [neighbors == target] on counts 0 through 8."""
    return sum(
        (-1) ** (degree - target) * comb(degree, target) * comb(neighbors, degree)
        for degree in range(target, 9)
    )


def local_rule_newton(alive: bool, neighbors: int) -> int:
    return count_indicator(neighbors, 3) + int(alive) * count_indicator(neighbors, 2)


def local_rule_anf(alive: bool, neighbors: int) -> int:
    # e_k evaluated on a Boolean neighborhood is binom(neighbors, k).
    birth = sum(comb(neighbors, degree) for degree in BIRTH_ANF_DEGREES)
    correction = sum(comb(neighbors, degree) for degree in SURVIVAL_CORRECTION_ANF_DEGREES)
    return (birth + int(alive) * correction) % 2
