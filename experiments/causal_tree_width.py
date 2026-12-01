"""Check balanced-subtree interfaces against the spacetime box lower bound."""

from dataclasses import dataclass
from itertools import product
from random import Random

from causal_strip_frontier import Site, rectangular_actions


@dataclass
class Node:
    scope: set[Site]
    marked: set[Site]
    children: tuple["Node", "Node"] | None = None


def assemble(actions: list[tuple[Site, set[Site]]], marks: set[Site], fraction: int) -> Node:
    if len(actions) == 1:
        (x, t, y), scope = actions[0]
        return Node(scope, {(t, x, y)} & marks)
    cut = max(1, len(actions) // fraction)
    left = assemble(actions[:cut], marks, fraction)
    right = assemble(actions[cut:], marks, fraction)
    return Node(left.scope | right.scope, left.marked | right.marked, (left, right))


def balanced_interface(root: Node) -> tuple[set[Site], set[Site]]:
    volume = len(root.marked)
    outside = set()
    current = root
    while 3 * len(current.marked) > 2 * volume:
        assert current.children is not None
        left, right = current.children
        if len(right.marked) > len(left.marked):
            left, right = right, left
        outside.update(right.scope)
        current = left
    assert volume <= 3 * len(current.marked) <= 2 * volume
    return current.marked, current.scope & outside


def mixed_lines(axes: tuple[range, range, range], inside: set[Site]) -> tuple[int, ...]:
    counts = []
    for axis in range(3):
        fixed = [i for i in range(3) if i != axis]
        count = 0
        for positions in product(*(axes[i] for i in fixed)):
            row = [0, 0, 0]
            row[fixed[0]], row[fixed[1]] = positions
            colors = set()
            for value in axes[axis]:
                row[axis] = value
                colors.add(tuple(row) in inside)
            count += len(colors) == 2
        counts.append(count)
    return tuple(counts)


if __name__ == "__main__":
    rng = Random(54)
    checked = 0
    for span, height, horizon in product((2, 5, 14), (1, 3, 7), (2, 5)):
        checks = rectangular_actions(span, height, horizon)
        column = sorted(checks, key=lambda row: row[0])
        temporal = sorted(checks, key=lambda row: (row[0][1], row[0][0], row[0][2]))
        rng.shuffle(checks)
        for layers in range(1, horizon + 1):
            halo = horizon - layers
            axes = (range(layers), range(span), range(-halo, height + halo))
            marks = set(product(*axes))
            for order, fraction in product((checks, column, temporal), (2, 3)):
                root = assemble(order, marks, fraction)
                assert root.marked == marks
                inside, interface = balanced_interface(root)
                line_counts = mixed_lines(axes, inside)
                assert all(count <= len(interface) for count in line_counts)
                volume = len(marks)
                assert len(inside) * (volume - len(inside)) <= volume * sum(
                    count * len(extent) for count, extent in zip(line_counts, axes)
                )
                assert volume <= 9 * sum(map(len, axes)) * len(interface)
                checked += 1
    print(f"{checked} balanced subtree interfaces met the spacetime box bound")
