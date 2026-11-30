"""Check the spatial endpoint family after one update from independent sparse seeds."""

from corner_feedback import RULES
from cvlab.life import Rule
from four_slot_chain import EAST_REPRESENTATIVE, SEEDS, local_step, to_east, west_message


LABELS = (0, 4, 48, 68)


def endpoint_rows(rule: Rule) -> dict[int, list[int]]:
    """Each public label acts right-to-left on the six possible seam messages."""
    assert all(to_east(state) == 0 for state in SEEDS)
    rows = {label: [0] * len(EAST_REPRESENTATIVE) for label in LABELS}
    for state in SEEDS:
        left_message = west_message(state & 7)
        for command in (0, 1):
            for raw in range(8):
                message = west_message(raw)
                report = local_step(rule, state, command, 0, raw) // 4
                assert report == local_step(rule, state, command, 0, EAST_REPRESENTATIVE[message]) // 4
                if report in rows:
                    rows[report][message] |= 1 << left_message
    return rows


def follow(row: list[int], pool: int) -> int:
    result = 0
    for message, targets in enumerate(row):
        if pool & (1 << message):
            result |= targets
    return result


def check_family(rows: dict[int, list[int]]) -> set[tuple[int, bool]]:
    """The right boundary is zero. Track whether any letter has changed from the forbidden word."""
    summaries = [(follow(rows[0], 1), False), (follow(rows[4], 1), True)]
    seen = set(summaries)
    for pool, changed in summaries:
        assert bool(follow(rows[48], pool)) == changed
        assert follow(rows[0], pool)
        for label in (68, 4):
            after = follow(rows[label], pool), changed or label == 4
            if after not in seen:
                seen.add(after)
                summaries.append(after)
    return seen


if __name__ == "__main__":
    for name, _, rule in RULES:
        rows = endpoint_rows(rule)
        print(f"{name}: {rows}; closed summaries {sorted(check_family(rows))}.")
