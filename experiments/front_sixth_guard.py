"""Check late half-plane isolation against direct planar evolution."""

from cvlab.life import highlife_rule, local_rule, step


def seed(width, reflected, exterior):
    sign = -1 if reflected else 1
    common = set(range(1, width + 1)) | {width + 2, width + 3, width + 11}
    incoming = {-x for x in exterior}
    return frozenset((sign * x, 0) for x in common | incoming)


def main():
    reads = 0
    live = 0
    for rule in [local_rule, highlife_rule]:
        for reflected in [False, True]:
            for width in [5, 19, 20, 106, 146]:
                base = seed(width, reflected, [])
                candidates = [
                    seed(width, reflected, range(1, width + 11)),
                    seed(width, reflected, range(2, width + 11, 3)),
                ]
                for age in range(1, 65):
                    base = step(base, rule=rule)
                    candidates = [step(board, rule=rule) for board in candidates]
                    if age >= 60:
                        sign = -1 if reflected else 1
                        line = [(sign * x, 5 - age) for x in range(width + 17)]
                        for board in candidates:
                            if any((pos in board) != (pos in base) for pos in line):
                                raise ValueError(f"{rule.__name__} crossed the guard at age {age}, width {width}")
                            reads += len(line)
                            live += sum(pos in base for pos in line)
    if live == 0:
        raise ValueError("The regression did not exercise any live sixth-line cells")
    print(f"Checked {reads} sixth-line observations, including {live} live reads.")


if __name__ == "__main__":
    main()
