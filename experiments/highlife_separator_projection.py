"""Check boundary projections of small implication graphs against assignment enumeration."""

from itertools import product


def graph_closures(size, edges, graph):
    reaches = [1 << i for i in range(size)]
    for bit, (source, target) in enumerate(edges):
        if graph >> bit & 1:
            reaches[source] |= 1 << target
    for middle in range(size):
        for source in range(size):
            if reaches[source] >> middle & 1:
                reaches[source] |= reaches[middle]

    closures = [0]
    for sources in range(1, 1 << size):
        first = sources & -sources
        closures.append(closures[sources - first] | reaches[first.bit_length() - 1])
    return closures


def project_boundary(boundary, positive, negative, closure):
    if closure[positive] & negative:
        return set()
    allowed = set()
    for ones in range(len(closure)):
        if ones & ~boundary:
            continue
        zeros = boundary ^ ones
        if not (closure[ones] & (negative | zeros) or closure[positive] & zeros):
            allowed.add(ones)
    return allowed


def check_projection(size):
    assignments = range(1 << size)
    edges = [(u, v) for u in range(size) for v in range(size) if u != v]
    pin_sets = [
        (
            sum(1 << i for i, pin in enumerate(pins) if pin == 1),
            sum(1 << i for i, pin in enumerate(pins) if pin == 2),
        )
        for pins in product(range(3), repeat=size)
    ]

    checks = 0
    for graph in range(1 << len(edges)):
        closure = graph_closures(size, edges, graph)
        present_edges = [edge for bit, edge in enumerate(edges) if graph >> bit & 1]
        satisfying_edges = [
            v for v in assignments if all(not (v >> u & 1) or v >> w & 1 for u, w in present_edges)
        ]
        for positive, negative in pin_sets:
            satisfying = [
                v for v in satisfying_edges if (v & positive) == positive and not v & negative
            ]
            for boundary in assignments:
                reference = {v & boundary for v in satisfying}
                projected = project_boundary(boundary, positive, negative, closure)
                if projected != reference:
                    raise AssertionError((graph, positive, negative, boundary, projected, reference))
                checks += 1
    return checks


if __name__ == "__main__":
    count = check_projection(4)
    print(f"{count} graph, pin, and boundary combinations matched the projection by reachability.")
