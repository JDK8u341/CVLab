"""Cross-check endpoint signatures with direct planar Life and HighLife."""

from cvlab.life import highlife_rule, local_rule, step


def endpoint_signatures(age, rule, lines=5):
    responses = {}
    for width in range(2 * age - 21, 2 * age):
        cells = frozenset((x, 0) for x in range(width))
        for _ in range(age):
            cells = step(cells, rule=rule)
        responses[width] = [
            sum(1 << band for band in range(lines) if (x, band - age) in cells)
            for x in range(width)
        ]

    signatures = []
    for count in range(7):
        prefix = 7 - count
        signatures.append((count, (0,) * prefix))
        for left in range(15):
            for right in range(prefix):
                band = responses[2 * age - 7 + right - left]
                positions = range(age - left, age - left + prefix)
                signatures.append((count, tuple(band[i] if 0 <= i < len(band) else 0 for i in positions)))
    return signatures


def main():
    cases = [(local_rule, (39, 49, 62, 60)), (highlife_rule, (36, 44, 28, 35))]
    for rule, expected in cases:
        base = [endpoint_signatures(age, rule) for age in range(28, 32)]
        actual = tuple(len(set(signatures)) for signatures in base)
        if actual != expected:
            raise ValueError(f"{rule.__name__} returned {actual}; expected {expected}")
        for age in range(12, 28):
            if endpoint_signatures(age, rule) != base[age % 4]:
                raise ValueError(f"{rule.__name__} had different endpoint signatures at age {age}")
        print(f"{rule.__name__}: {expected} at ages 12–31, indexed by age modulo four")


if __name__ == "__main__":
    main()
