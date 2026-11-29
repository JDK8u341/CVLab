"""Check split-column Boolean cubes with an independent two-dimensional simulation."""

from cvlab.life import Cell, Rule, highlife_rule, local_rule, step


def count_live_outputs(sites: tuple[Cell, ...], time: int, target: Cell, rule: Rule,
                       shape: Cell | None = None) -> int:
    live = 0
    for flags in range(1 << len(sites)):
        cells = frozenset(site for i, site in enumerate(sites) if flags & (1 << i))
        for _ in range(time):
            cells = step(cells, shape=shape, rule=rule)
        live += target in cells
    return live


def check_clipped_rows(rule: Rule) -> None:
    for time in range(6):
        width = 2 * time + 1
        sites = tuple((x, 0) for x in range(width))
        assert count_live_outputs(sites, time, (time, 0), rule, shape=(width, 1)) == 1


def check_plane(rule: Rule) -> None:
    for time, heights in ((1, (0, 0, 0)), (2, (0, 0, 1, 1, 1)), (3, (0, 0, 0, 1, 0, 0, 0))):
        sites = tuple(enumerate(heights))
        live = count_live_outputs(sites, time, (time, 1), rule)
        print(f"{rule.__name__}, plane, time {time}, {len(sites)} optional sites: "
              f"{live} live outputs among {1 << len(sites)} corners, parity {live % 2}.")
        assert live % 2 == 1


def check_periodic_row_embedding() -> None:
    for time in range(5):
        columns = [frozenset((x, y) for y in range(-time, time + 1) if y % 2 == 0)
                   for x in range(2 * time + 1)]
        live = 0
        for mask in range(1 << len(columns)):
            cells = frozenset(cell for i, column in enumerate(columns) if mask & (1 << i) for cell in column)
            for _ in range(time):
                cells = step(cells)
            live += (time, 0) in cells
        assert live == 1
    print("Life, finite pieces of the even-row embedding: exactly one live center at each time 0 through 4.")


def row_observation_rank(width: int, rule: Rule) -> int:
    states = [frozenset((x, 0) for x in range(width) if mask & (1 << x))
              for mask in range(1 << width)]
    basis: dict[int, int] = {}
    while any(states):
        for x in range(width):
            row = sum(1 << mask for mask, state in enumerate(states) if (x, 0) in state)
            while row:
                pivot = row.bit_length() - 1
                if pivot not in basis:
                    basis[pivot] = row
                    break
                row ^= basis[pivot]
        states = [step(state, shape=(width, 1), rule=rule) for state in states]
    return len(basis)


if __name__ == "__main__":
    check_periodic_row_embedding()
    for rule in (local_rule, highlife_rule):
        check_clipped_rows(rule)
        check_plane(rule)
        ranks = [row_observation_rank(width, rule) for width in range(1, 11)]
        print(f"{rule.__name__}, clipped rows of widths 1 through 10: ranks {ranks}.")
        assert ranks == [(width + 1) ** 2 // 4 for width in range(1, 11)]
