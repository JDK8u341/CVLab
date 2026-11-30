"""Find the required joint window lengths when retaining selected corner projections."""

import argparse
from collections.abc import Callable
from functools import lru_cache

from corner_feedback import RULES
from cvlab.life import Rule, local_rule
from reachable_corner import FAR, NEAR, SEEDS, physical_model, scan
from wire_protocol import paired_view


type MonitorState = tuple[int | None, int, tuple[int, ...], int]


def live_graph(outputs: list[int], moves: list[list[int]], alphabet_size: int,
               views: list[Callable[[int], object]]) -> tuple[list[MonitorState], list[list[int]], list[list[tuple[int, int]]]]:
    """List live states, live edges, and (letter, surviving view mask) on minimal forbidden exits."""
    sentinel = 1 << len(outputs)
    matching = [[sum(1 << i for i, out in enumerate(outputs) if out == symbol)
                 for symbol in range(alphabet_size)]]
    for view in views:
        projected = [view(symbol) for symbol in range(alphabet_size)]
        matching.append([sum(1 << i for i, out in enumerate(outputs) if projected[out] == expected)
                         for expected in projected])
    successor_masks = [sum(1 << target for target in set(row)) for row in moves]

    @lru_cache(maxsize=None)
    def successors(mask: int) -> int:
        if mask == sentinel:
            return sentinel - 1
        result = 0
        while mask:
            bit = mask & -mask
            result |= successor_masks[bit.bit_length() - 1]
            mask ^= bit
        return result

    initial = (None, sentinel, (sentinel,) * len(views), sentinel)
    states = [initial]
    indices = {initial: 0}
    outgoing: list[list[int]] = []
    forbidden: list[list[tuple[int, int]]] = []
    for previous, joint, observers, tail in states:
        outgoing.append([])
        forbidden.append([])
        for symbol in range(alphabet_size):
            next_joint = successors(joint) & matching[0][symbol]
            next_tail = tail if previous is None else successors(tail) & matching[0][symbol]
            next_views = tuple(successors(old) & match[symbol] for old, match in zip(observers, matching[1:], strict=True))
            if next_joint:
                after = (symbol, next_joint, next_views, next_tail)
                if after not in indices:
                    indices[after] = len(states)
                    states.append(after)
                outgoing[-1].append(indices[after])
            elif next_tail:
                forbidden[-1].append((symbol, sum(1 << i for i, view in enumerate(next_views) if view)))
    return states, outgoing, forbidden


def corner_views(omissions: tuple[int, ...]) -> list[Callable[[int], object]]:
    return [lambda out, omit=omit: paired_view(out, omit) for omit in omissions]


def budgets(outgoing: list[list[int]], forbidden: list[list[tuple[int, int]]], kept: int) -> list[int | None] | None:
    """Maximum distances to an eligible exit, or an unbounded result if a productive cycle exists."""
    terminal = [any(mask & kept == kept for _, mask in row) for row in forbidden]
    prior: list[int | None] = [None] * len(outgoing)
    for _ in range(len(outgoing) + 1):
        next_budgets = []
        for row, exits in zip(outgoing, terminal, strict=True):
            lengths = [1] if exits else []
            lengths.extend(length + 1 for successor in row if (length := prior[successor]) is not None)
            next_budgets.append(max(lengths, default=None))
        if prior == next_budgets:
            return prior
        prior = next_budgets
    return None


def emit_rank_catalogue(n: int, alphabet_size: int, catalogue: list[MonitorState], ranks: list[int | None]) -> None:
    print(f"private def catalogue : List (ForbiddenBoundEntry {n} (Fin {alphabet_size})) := [")
    rows = []
    for (previous, joint, views, tail), rank in zip(catalogue, ranks, strict=True):
        last = "none" if previous is None else f"some {previous}"
        budget = "none" if rank is None else f"some {rank}"
        codes = ", ".join(map(hex, views))
        rows.append(f"  ⟨⟨⟨{last}, {hex(joint)}, [{codes}]⟩, {hex(tail)}⟩, {budget}⟩")
    print(",\n".join(rows))
    print("]\n")


def emit_bound(name: str, recognizer: str, rule_name: str, rule: Rule, driver: tuple[int, int],
               reach: str, omissions: tuple[int, ...]) -> None:
    far = driver == FAR
    raw = scan(SEEDS, *physical_model(rule, driver))
    catalogue, outgoing, forbidden = live_graph(raw[1], raw[2], 32, corner_views(omissions))
    ranks = budgets(outgoing, forbidden, (1 << len(omissions)) - 1)
    assert ranks is not None and ranks[0] == 3
    n = len(raw[0])
    point = f"({driver[0]},{driver[1]})"
    physical = f"(drivenCorner {rule_name} {point})"
    source = f"{reach}.{'rawModel' if far else 'source'}"
    states = f"{reach}.{'rawStates' if far else 'states'}"
    checked = f"{reach}.{'raw_search' if far else 'search'}"
    selected = "[" + ", ".join(f"retainPorts {i}" for i in omissions) + "]"
    flags = "[" + ", ".join("true" for _ in omissions) + "]"
    print(f"\nnamespace {name}\n")
    print(f"private def model := {recognizer}.sourceTable.machine")
    print(f"private def starts := List.finRange {n}")
    print(f"private def views : List (Fin 32 → Nat) := {selected}")
    print(f"private def flags : List Bool := {flags}\n")
    emit_rank_catalogue(n, 32, catalogue, ranks)
    print("private theorem verified : model.verifyForbiddenBound model.emit starts views")
    print("    (List.finRange 32) flags 3 (some 3) catalogue = true := by decide +kernel\n")
    print("theorem exact (word : List (Fin 32)) :")
    print(f"    {physical}.WireAllowed {physical}.emit {states} word ↔")
    print(f"    (∀ factor, factor <:+: word → factor.length ≤ 3 → {physical}.WireAllowed {physical}.emit {states} factor) ∧")
    print(f"    ∀ view ∈ ({selected} : List (Fin 32 → Nat)), {physical}.WireAllowed (view ∘ {physical}.emit) {states} (word.map view) := by")
    print("  have exactOnTable := model.bounded_description_of_check model.emit starts views")
    print("    (fun _ _ _ => mem_finRange _) (List.finRange 32) mem_finRange flags 3 (some 3) catalogue verified word")
    print("  have transfer {Visible : Type} [DecidableEq Visible] (read : Fin 32 → Visible) (xs : List Visible) :")
    print(f"      model.WireAllowed (read ∘ model.emit) starts xs ↔ {physical}.WireAllowed (read ∘ {physical}.emit) {states} xs := by")
    print(f"    unfold model starts\n    rw [{recognizer}.source_checked]")
    print(f"    exact {physical}.restrictClosed_wire_language {states}")
    print(f"      ({source}.reachable_list_closed _ _ {checked}) read xs")
    print("  have full (xs : List (Fin 32)) : model.WireAllowed model.emit starts xs ↔")
    print(f"      {physical}.WireAllowed {physical}.emit {states} xs := transfer id xs")
    print(f"  have kept : selectedViews views flags = {selected} := rfl")
    print("  simpa only [full, transfer, kept] using exactOnTable\n")
    print(f"end {name}")


def certificate() -> None:
    print("/- Generated by experiments/forbidden_frontier.py --lean. -/")
    print("import CVLab.Certificates.WireRecognizers\nimport CVLab.ForbiddenBounds\n\nnamespace CVLab\nopen BoundaryMachine\n")
    print("set_option maxRecDepth 50000\nset_option maxHeartbeats 60000000\nset_option Elab.async false")
    emit_bound("LifeFarThreeWindows", "LifeFarRecognizer", "life", local_rule, FAR, "CornerReachable", ())
    for name, rule_name, rule in RULES:
        for omissions in ((),) if name == "Life" else ((1,), (2,)):
            suffix = "" if not omissions else f"View{omissions[0]}"
            emit_bound(f"{name}NearThreeWindows{suffix}", f"{name}NearRecognizer", rule_name, rule, NEAR,
                       f"{name}AdjacentDriver", omissions)
    print("\nend CVLab")


def experiment() -> None:
    print("Masks 0 through 7, set bit i to retain the pair omitting port i (core, right, top).")
    for name, _, rule in RULES:
        for driver in (FAR, NEAR):
            raw = scan(SEEDS, *physical_model(rule, driver))
            states, edges, forbidden = live_graph(raw[1], raw[2], 32, corner_views((0, 1, 2)))
            thresholds = ["unbounded" if (rank := budgets(edges, forbidden, mask)) is None else rank[0] or 0
                          for mask in range(8)]
            print(f"{name} {driver}: {thresholds} ({len(states)} states, {sum(map(len, edges))} live edges, "
                  f"{sum(map(len, forbidden))} minimal forbidden exits)")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="generate Lean certificates")
    if parser.parse_args().lean:
        certificate()
    else:
        experiment()
