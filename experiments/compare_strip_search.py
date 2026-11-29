"""Compare bounded strip paths against full initial-state enumeration."""

from itertools import product

from cvlab.algebra import local_rule_anf
from cvlab.life import Pattern, Rule, highlife_rule, local_rule, step, translate
from cvlab.strip import patterns


def direct(width: int, height: int, period: int, dy: int, rule: Rule) -> set[Pattern]:
    board = tuple(product(range(width), range(height)))
    inside = set(board)
    found = set()
    for mask in range(1 << len(board)):
        initial = frozenset(cell for i, cell in enumerate(board) if mask & (1 << i))
        state = initial
        for _ in range(period - 1):
            state = step(state, rule=rule)
            if not state <= inside:
                break
        else:
            if step(state, rule=rule) == translate(initial, (0, dy)):
                found.add(initial)
    return found


def compare(width: int, name: str, rule: Rule) -> None:
    calls = 0

    def counted(alive: bool, neighbors: int) -> bool:
        nonlocal calls
        calls += 1
        return rule(alive, neighbors)

    expected = direct(width, 3, 2, 0, counted)
    direct_calls, calls = calls, 0
    actual = list(patterns(width, 3, period=2, rule=counted))
    assert len(actual) == len(expected) and set(actual) == expected
    if rule is local_rule:
        polynomial = list(patterns(width, 3, period=2, rule=lambda c, n: bool(local_rule_anf(c, n))))
        assert polynomial == actual
    oscillators = sum(step(cells, rule=rule) != cells for cells in actual)
    print(f"{name}: {width} × 3, P=2, d=(0, 0), {1 << (3 * width)} initial states; "
          f"{len(actual)} accepted, including {oscillators} phase configurations of least period 2.")
    print(f"  Rule calls: state enumeration {direct_calls}, strip search {calls}.")


if __name__ == "__main__":
    for width, (name, rule) in product((3, 5), (("Life", local_rule), ("HighLife", highlife_rule))):
        compare(width, name, rule)
