"""Compare verified full Life history codecs with exhaustive model sets and a path recurrence."""

from collections import defaultdict
from itertools import product
from math import prod
from subprocess import run

from delayed_block_graph_histories import FREE, OFF, ON, REPO, RUNNER, surviving_assignments


def accepts(source, target, side, loop):
    # OFF and ON for an edge name denote low and up. Each endpoint which
    # can be selected needs an available, compatible choice on that edge.
    return ((not loop or source == OFF)
            and (source != ON or side == OFF)
            and (target != ON or side == ON)
            and (side != ON or source == OFF)
            and (side != OFF or target == OFF))


def local_signatures(n, graph, words):
    return {word for word in words
            if all(accepts(word[u], word[v], word[n+j], u == v)
                   for j, (u, v) in enumerate(graph))}


# Eliminate the local auxiliary trit at its owning edge, retaining its multiplicity.
WEIGHTS = [[sum(accepts(s, t, a, False) for a in range(3)) for t in range(3)] for s in range(3)]


def factorized_count(n, graph):
    def weight(word, u, v):
        if u == v:
            return 3 if word[u] == OFF else 0
        return WEIGHTS[word[u]][word[v]]

    return sum(prod(weight(word, u, v) for u, v in graph) for word in product(range(3), repeat=n))


def path_count(n):
    row = [1, 1, 1]
    for _ in range(1, n):
        row = [sum(row[s] * WEIGHTS[s][t] for s in range(3)) for t in range(3)]
    return sum(row) if n else 1


def physical_choices(n, graph):
    # LifeIndependent.extend allows both auxiliary templates when both
    # endpoints are off. An active source forces low, an active target up.
    models = []
    for vertices in range(1 << n):
        sides = []
        for u, v in graph:
            source, target = vertices & (1 << u), vertices & (1 << v)
            sides.append(() if source and target else (0,) if source else (1,) if target else (0, 1))
        for choice in product(*sides):
            models.append(vertices | sum(bit << (n+j) for j, bit in enumerate(choice)))
    return models


def signature(survivors, names):
    result = []
    for i in range(names):
        values = {bool(bits & (1 << i)) for bits in survivors}
        result.append(FREE if len(values) == 2 else ON if True in values else OFF)
    return tuple(result)


def check(n, graph):
    names = n + len(graph)
    choices = physical_choices(n, graph)
    words = list(product(range(3), repeat=names))
    classes = {surviving_assignments(word, choices) for word in words}
    classes.discard(frozenset())
    signatures = {signature(models, names) for models in classes}
    assert len(signatures) == len(classes) and local_signatures(n, graph, words) == signatures, (n, graph)
    assert factorized_count(n, graph) == len(classes), (n, graph)
    return len(classes) + 1


if __name__ == "__main__":
    output = run([*RUNNER, "life"], cwd=REPO, text=True, capture_output=True, check=True).stdout
    decoded = defaultdict(list)
    for line in output.splitlines():
        name, mask = line.split()
        decoded[name].append(int(mask))
    examples = {"single": (2, [(0, 1)]), "parallel": (2, [(0, 1), (0, 1)]),
                "loop": (1, [(0, 0)]), "reverse": (2, [(0, 1), (1, 0)]),
                "fork": (3, [(2, 1), (2, 0)])}
    assert decoded.keys() == examples.keys()
    for name, (n, graph) in examples.items():
        assert sorted(decoded[name]) == sorted(physical_choices(n, graph)), name
    print(f"{sum(map(len, decoded.values()))} physical programs on five layouts agree at all probe names")
    run([*RUNNER, "life-histories"], cwd=REPO, check=True)
    lines = run([*RUNNER, "life-tables"], cwd=REPO, text=True, capture_output=True, check=True).stdout.splitlines()
    counts = {(n, i): value for n, i, value in (map(int, line.split()) for line in lines)}
    graphs = 0
    for n in (1, 2, 3):
        arcs = list(product(range(n), repeat=2))
        index = 0
        for length in (0, 1, 2):
            for graph in product(arcs, repeat=length):
                assert check(n, graph) == counts.pop((n, index)), (n, graph)
                index += 1
                graphs += 1
    assert not counts
    single = check(2, [(0, 1)])
    parallel = check(2, [(0, 1), (0, 1)])
    loop = check(1, [(0, 0)])
    print(f"{graphs} ordered Life multigraphs: Lean catalogs, ternary signatures and exact model sets agree")
    print(f"labels including contradiction: one edge {single}, parallel pair {parallel}, one loop {loop}")
    assert WEIGHTS == [[1, 2, 0], [2, 3, 1], [0, 1, 0]]
    for n in range(1, 5):
        assert path_count(n) + 1 == check(n, [(i, i+1) for i in range(n-1)])
    out = run([*RUNNER, "life-scale"], cwd=REPO, text=True, capture_output=True, check=True).stdout
    vertices, edges, width, nodes, count, bits = map(int, out.split())
    assert (vertices, edges, width) == (1024, 1023, 3)
    assert count == path_count(vertices) and bits == count.bit_length()
    print(f"full Life path: {vertices} vertices, {edges} auxiliary names, {nodes} nodes, {bits} label bits")
