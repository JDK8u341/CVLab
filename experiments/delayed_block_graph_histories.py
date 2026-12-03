"""Compare a candidate local history representation with exact small independent-set model sets."""

from itertools import combinations_with_replacement, product

FREE, OFF, ON = range(3)


def surviving_assignments(history, models):
    return frozenset(
        bits for bits in models
        if all(state == FREE or (state == ON) == bool(bits & (1 << i))
               for i, state in enumerate(history))
    )


def allows_edge(word, u, v):
    if u == v:
        return word[u] == OFF
    return ((word[u] != ON or word[v] == OFF)
            and (word[v] != ON or word[u] == OFF))


def compare(n):
    pairs = list(combinations_with_replacement(range(n), 2))
    words = list(product((FREE, OFF, ON), repeat=n))
    graphs = 0
    for enabled in product((False, True), repeat=len(pairs)):
        graph = [edge for edge, present in zip(pairs, enabled) if present]
        models = [bits for bits in range(1 << n)
                  if all(not (bits & (1 << u) and bits & (1 << v)) for u, v in graph)]
        residuals = {surviving_assignments(word, models) for word in words}
        residuals.discard(frozenset())
        local = {word for word in words if all(allows_edge(word, *edge) for edge in graph)}
        # Recover each digit from its two one-site continuations.
        signatures = {
            tuple(FREE if {bool(bits & (1 << i)) for bits in residual} == {False, True}
                  else ON if any(bits & (1 << i) for bits in residual) else OFF
                  for i in range(n))
            for residual in residuals
        }
        assert len(residuals) == len(signatures) and signatures == local, (n, graph)
        graphs += 1
    return graphs


def path_count(n):
    # Every additional vertex interacts only with its predecessor.
    if n == 0:
        return 1
    free = off = on = 1
    for _ in range(1, n):
        free, off, on = free + off, free + off + on, off
    return free + off + on


if __name__ == "__main__":
    for n in range(1, 5):
        print(f"{n} vertices: model sets and local signatures agree on all {compare(n)} graphs")
    assert [path_count(n) for n in range(5)] == [1, 3, 6, 14, 31]
    labels = path_count(1024) + 1
    print(f"1024-vertex path candidate: {(labels - 1).bit_length()} bits including the empty residual")
