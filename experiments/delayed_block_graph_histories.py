"""Compare verified HighLife history catalogs with explicit small model sets and a path recurrence."""

from itertools import combinations_with_replacement, product
from pathlib import Path
from subprocess import run

REPO = Path(__file__).resolve().parents[1]
RUNNER = ["lake", "env", "lean", "--run", "experiments/delayed_block_graph_histories.lean"]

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


def compare(n, counts):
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
        mask = sum(1 << i for i, present in enumerate(enabled) if present)
        assert len(residuals) == counts.pop((n, mask)), (n, graph)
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
    run(RUNNER, cwd=REPO, check=True)
    lines = run([*RUNNER, "tables"], cwd=REPO, text=True, capture_output=True, check=True).stdout.splitlines()
    counts = {(n, mask): total for n, mask, total in (map(int, line.split()) for line in lines)}
    for n in range(1, 5):
        print(f"{n} vertices: model sets, signatures and Lean counts agree on all {compare(n, counts)} graphs")
    assert not counts
    assert [path_count(n) for n in range(5)] == [1, 3, 6, 14, 31]
    output = run([*RUNNER, "scale"], cwd=REPO, text=True, capture_output=True, check=True).stdout
    tag, n, width, nodes, count, bits = output.split()
    assert tag == "path" and (int(n), int(width)) == (1024, 3)
    assert int(count) == path_count(int(n)) and int(bits) == int(count).bit_length()
    print(f"{n}-vertex path: width {width}, {nodes} nodes, {bits} bits including the impossible history")
