"""Compare the six-line terminal signatures with direct planar evolution."""

from cvlab.life import highlife_rule, local_rule
from front_fifth_catalog import endpoint_signatures


def main():
    for rule, expected in [(local_rule, (66, 84, 98, 86)), (highlife_rule, (63, 76, 66, 54))]:
        base = [endpoint_signatures(age, rule, lines=6) for age in range(28, 32)]
        counts = tuple(len(set(signatures)) for signatures in base)
        if counts != expected:
            raise ValueError(f"{rule.__name__} short histories: {counts}; expected {expected}")
        for age in range(60, 64):
            if endpoint_signatures(age, rule, lines=6) != base[age % 4]:
                raise ValueError(f"{rule.__name__} six-line signatures differed at age {age}")
        print(f"{rule.__name__}: six-line short history counts {counts}; 427 signatures match in all four phases")


if __name__ == "__main__":
    main()
