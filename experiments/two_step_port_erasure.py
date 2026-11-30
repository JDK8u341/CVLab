"""Find the first two-tile endpoint missed by each one-coordinate internal erasure."""

from itertools import product

from corner_feedback import RULES
from cvlab.life import Rule
from spatial_endpoint_duration import advance, members, port_tables


def examples(rule: Rule) -> tuple[tuple[int, int], ...]:
    left_boundary, right_boundary, tables = port_tables(rule, 2)
    histories = list(product(range(6), range(4), range(6)))
    from_right = [advance(row, members(right_boundary)) for row in tables]
    into_left = [sum(1 << port for port, possible in row.items() if possible & left_boundary) for row in tables]
    failures = []
    for erased in range(3):
        classes = {}
        keys = [classes.setdefault(h[:erased] + h[erased+1:], len(classes)) for h in histories]

        def projected(mask: int) -> int:
            return sum(1 << key for key in {keys[port] for port in members(mask)})

        right_images = list(map(projected, from_right))
        left_images = list(map(projected, into_left))
        found = next((left, right) for right, left in product(range(128), repeat=2)
                     if not (from_right[right] & into_left[left]) and (right_images[right] & left_images[left]))
        failures.append(found)
    return tuple(failures)


if __name__ == "__main__":
    for name, _, rule in RULES:
        print(f"{name}: {examples(rule)}.")
