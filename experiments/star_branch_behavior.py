"""Enumerate fixed-horizon center observations for the thirteen-cell branched layout."""

from math import prod

from corner_feedback import RULES
from cvlab.life import Rule

CENTER = ((0, 0), (0, -1), (0, 1), (1, 0))
ARMS = (
    ((-1, -1), (-2, -2)),
    ((-1, 1), (-2, 2), (-3, 3)),
    ((1, -1), (2, -2), (3, -3), (4, -4)),
)


def step_table(rule: Rule) -> list[int]:
    sites = CENTER + sum(ARMS, ())
    neighbors = [sum(1 << j for j, (r, s) in enumerate(sites)
                     if i != j and max(abs(x - r), abs(y - s)) <= 1)
                 for i, (x, y) in enumerate(sites)]
    return [sum(1 << i for i, local in enumerate(neighbors)
                if rule(bool(state >> i & 1), (state & local).bit_count()))
            for state in range(1 << len(sites))]


def arm_profiles(after: list[int], arm: int) -> list[tuple[int, ...]]:
    count = 1 << len(ARMS[arm])
    shift = len(CENTER) + sum(len(a) for a in ARMS[:arm])
    field = (count - 1) << shift
    exterior = [state for state in range(len(after)) if not state & field]
    center_mask = (1 << len(CENTER)) - 1
    return [tuple(after[state | (raw << shift)] & center_mask for state in exterior)
            for raw in range(count)]


def report(rule: Rule) -> None:
    transition = step_table(rule)
    after = list(range(len(transition)))
    for steps in range(1, 5):
        after = [transition[state] for state in after]
        classes = [len(set(arm_profiles(after, arm))) for arm in range(len(ARMS))]
        print(f"  {steps} step(s): per-arm classes {classes}; product {prod(classes)}.")


if __name__ == "__main__":
    for name, _, rule in RULES:
        print(name)
        report(rule)
