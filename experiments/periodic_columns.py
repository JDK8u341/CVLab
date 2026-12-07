"""Compare cyclic-column updates against planar replay and local truth tables."""

from itertools import product
from random import Random

from cvlab.life import MOORE_OFFSETS, Rule, highlife_rule, local_rule, step

Site = tuple[int, int]


def cyclic_step(period: int, grid: set[Site], rule: Rule) -> set[Site]:
    candidates = {
        ((x - dx) % period, y - dy)
        for x, y in grid
        for dx, dy in ((0, 0), *MOORE_OFFSETS)
    }
    return {
        (x, y) for x, y in candidates
        if rule((x, y) in grid, sum(
            ((x + dx) % period, y + dy) in grid for dx, dy in MOORE_OFFSETS
        ))
    }


def compare_plane(period: int, rule: Rule, horizon: int) -> None:
    random = Random(2026 + period)
    cyclic = {
        (x, y) for x in range(period) for y in range(-12, 13) if random.getrandbits(1)
    }
    edge = horizon + period
    plane = {
        (x, y) for x in range(-edge, edge + 1) for j, y in cyclic if x % period == j
    }
    for time in range(horizon + 1):
        margin = edge - time
        assert {(x, y) for x, y in plane if -margin <= x <= margin} == {
            (x, y) for x in range(-margin, margin + 1) for j, y in cyclic if x % period == j
        }
        if time < horizon:
            plane = step(plane, rule=rule)
            cyclic = cyclic_step(period, cyclic, rule)


def compare_arrival(period: int, rule: Rule, horizon: int) -> int:
    random = Random(4080 + period)
    reads = 0
    for row in (set(range(period)), {0}, {x for x in range(period) if random.getrandbits(1)}):
        origin = -3
        margin = horizon + period
        # Add arbitrary rows on the populated side of the line.
        initial = {
            (x, y) for x in range(period) for y in range(origin + 1, origin + 5)
            if random.getrandbits(1)
        }
        initial.update((x, origin) for x in row)
        plane = {(x, y) for x in range(-margin, margin + 1) for i, y in initial if x % period == i}
        for t in range(horizon + 1):
            for x in range(-period, period + 1):
                expected = all((x+d) % period in row for d in range(-t, t+1))
                assert ((x, origin-t) in plane) == expected
                assert (x, origin-t-1) not in plane
                reads += 2
            if t < horizon:
                plane = step(plane, rule=rule)
    return reads


def sparse_trail(period: int, holes: tuple[int, ...], time: int, x: int) -> bool:
    if not holes:
        return time % 2 == 1
    left = min((x - hole) % period for hole in holes)
    right = min((hole - x) % period for hole in holes)
    if not left or not right or not time:
        return False
    lo, hi = x - left + 2, x + right - 2
    cycles = min((time - 1) // 4, max(0, hi - lo) // 8)
    lo += 4 * cycles
    hi -= 4 * cycles
    remaining = min(8, time - 1 - 4 * cycles)
    front = [lo <= z <= hi for z in range(x - remaining, x + remaining + 1)]
    trail = front.copy()
    for _ in range(remaining):
        trail = [
            local_rule(b, a + c + d + e + f)
            for a, b, c, d, e, f in zip(front, front[1:], front[2:], trail, trail[1:], trail[2:])
        ]
        front = [a and b and c for a, b, c in zip(front, front[1:], front[2:])]
    return trail[0]


def sparse_inner(period: int, holes: tuple[int, ...], time: int, x: int) -> bool:
    if not holes:
        return time % 2 == 1
    left = min((x - hole) % period for hole in holes)
    right = min((hole - x) % period for hole in holes)
    if not left or not right or not time:
        return False
    lo, hi = x - left + 2, x + right - 2
    cycles = min((time - 1) // 4, max(0, hi - lo) // 8)
    lo += 4 * cycles
    hi -= 4 * cycles
    remaining = time - 1 - 4 * cycles
    if hi - lo >= 8:
        assert remaining < 4
        if remaining in (0, 2):
            return lo <= x <= hi
        if remaining == 1:
            return x in (lo - 1, hi + 1)
        return x in (lo, hi)
    # Recompute the terminal trajectory on ten cells including both margins.
    index = x - lo + 1
    if not 0 <= index < 10 or remaining >= 7:
        return False
    front = [1 <= i <= hi - lo + 1 for i in range(10)]
    trail = front.copy()
    inner = front.copy()
    for _ in range(remaining):
        a, b, c = ([False, *signal, False] for signal in (front, trail, inner))
        front = [all(a[j-1:j+2]) for j in range(1, 11)]
        trail = [
            local_rule(a[j], a[j-1] + a[j+1] + sum(b[j-1:j+2]))
            for j in range(1, 11)
        ]
        inner = [
            local_rule(b[j], sum(a[j-1:j+2]) + b[j-1] + b[j+1] + sum(c[j-1:j+2]))
            for j in range(1, 11)
        ]
    return inner[index]


def sparse_fourth(period: int, holes: tuple[int, ...], time: int, x: int) -> bool:
    if not holes or not time:
        return False
    left = min((x - hole) % period for hole in holes)
    right = min((hole - x) % period for hole in holes)
    if not left or not right:
        return False
    lo, hi = x - left + 2, x + right - 2
    cycles = min((time - 1) // 4, max(0, hi - lo) // 8)
    lo += 4 * cycles
    hi -= 4 * cycles
    remaining = time - 1 - 4 * cycles
    if hi - lo >= 8:
        assert remaining < 4
        if remaining == 0:
            return cycles > 0 and x in (lo - 4, hi + 4)
        if remaining == 1:
            return x in (lo, hi)
        if remaining == 2:
            return x in (lo - 1, lo, hi, hi + 1)
        return x in (lo - 1, hi + 1)
    # Replay the bounded terminal strip independently of the Lean table.
    index = x - lo + 4
    if not 0 <= index < 16 or remaining >= 9:
        return False
    width = max(0, hi - lo + 1)
    front = [4 <= i < 4 + width for i in range(16)]
    fourth = [cycles > 0 and i in (0, width + 7) for i in range(16)]
    band = [front, front, front, fourth]
    for _ in range(remaining):
        padded = [[False] * 18, [False] * 18, *([False, *line, False] for line in band)]
        band = [
            [
                local_rule(padded[j+1][i], sum(
                    sum(line[i-1:i+2]) for line in padded[j:j+3]
                ) - padded[j+1][i])
                for i in range(1, 17)
            ]
            for j in range(4)
        ]
    return band[3][index]


def compare_trail(period: int, holes: tuple[int, ...], rule: Rule, horizon: int) -> int:
    grid = {(x, 0) for x in range(period) if x not in holes}
    for time in range(horizon + 1):
        for x in range(-period, period + 1):
            read = sparse_trail(period, holes, time, x)
            assert read == ((x % period, 1 - time) in grid), (period, holes, time, x)
            assert read == ((x % period, time - 1) in grid), (period, holes, time, x)
            inner = sparse_inner(period, holes, time, x)
            assert inner == ((x % period, 2 - time) in grid), (period, holes, time, x)
            assert inner == ((x % period, time - 2) in grid), (period, holes, time, x)
            fourth = sparse_fourth(period, holes, time, x)
            assert fourth == ((x % period, 3 - time) in grid), (period, holes, time, x)
            assert fourth == ((x % period, time - 3) in grid), (period, holes, time, x)
        if time < horizon:
            grid = cyclic_step(period, grid, rule)
    return 2 * (horizon + 1) * (2 * period + 1)


def check_fifth_disagreement_and_crossing() -> None:
    for mask in range(1 << 9):
        row = {x for i, x in enumerate(range(-4, 5)) if mask >> i & 1}
        life = highlife = {(x, 0) for x in row}
        for t in range(1, 5):
            life = step(life, rule=local_rule)
            highlife = step(highlife, rule=highlife_rule)
            changed = {
                (x, 0) for x in row if all(z in row for z in range(x-3, x+4))
            } if t == 4 else set()
            assert life ^ highlife == changed
            assert not life - highlife
    offsets = (*range(-5, 0), *range(1, 6))
    for mask in range(1 << len(offsets)):
        row = {x for i, x in enumerate(offsets) if mask >> i & 1}
        def run(side: int, length: int) -> bool:
            return all(side * d in row for d in range(1, length + 1))

        expected = run(-1, 3) and run(1, 3) and (run(-1, 5) != run(1, 5))
        for rule in (local_rule, highlife_rule):
            grid = {(x, 0) for x in row}
            for t in range(1, 6):
                grid = step(grid, rule=rule)
                assert ((0, 4 - t) in grid) == (t == 5 and expected)
    print("The generation-four disagreement and generation-five hole formula matched 512 and 1024 planar seed windows.")


def check_fifth_separators(rule: Rule) -> int:
    reads = 0
    for width in (3, 5, 9, 17):
        patterns = (0, (1 << width) - 1, 0b10101010101010101, (1 << width) - 1 - (1 << (width // 2)))
        for mask in patterns:
            piece = {(i, 0) for i in range(width) if mask >> i & 1}
            extended = piece | {(i, 0) for i in (*range(-31, -2), *range(width+2, width+31))}
            for time in range(21):
                for sign in (-1, 1):
                    y = sign * (4 - time)
                    for x in range(-2, width + 2):
                        assert ((x, y) in piece) == ((x, y) in extended)
                        if x < 0 or width <= x:
                            assert (x, y) not in extended
                        reads += 1
                if time < 20:
                    piece = step(piece, rule=rule)
                    extended = step(extended, rule=rule)
    return reads


def check_fifth_run_exchange(rule: Rule) -> tuple[int, int]:
    def read_pulse(seed: set[int], gap: int) -> bool:
        short = [all(gap + sign * d in seed for d in range(1, 4)) for sign in (-1, 1)]
        long = [all(gap + sign * d in seed for d in range(1, 6)) for sign in (-1, 1)]
        return all(short) and long[0] != long[1]

    hole_reads = 0
    run_reads = 0
    for left in (0, 3, 4, 5, 7, 11):
        for width in (1, 3, 4, 5, 6, 7, 8, 11, 18):
            for right in (0, 3, 4, 5, 7, 11):
                holes = (0, width + 1)
                run = set(range(1, width + 1))
                seed = run | set(range(-left, 0)) | set(range(width + 2, width + 2 + right))
                pulses = tuple(read_pulse(seed, x) for x in holes)
                plane = {(x, 0) for x in seed}
                local = {(x, 0) for x in run}
                for age in range(25):
                    height = 4-age
                    for hole, pulse in zip(holes, pulses):
                        assert ((hole, height) in plane) == (age == 5 and pulse)
                        hole_reads += 1
                    assert all(((x, height) in plane) == ((x, height) in local) for x in run)
                    run_reads += width
                    if age == 5:
                        local |= {(x, height) for x, pulse in zip(holes, pulses) if pulse}
                    plane = step(plane, rule=rule)
                    # Keep only the five moving lines and clamp the two guards after the exchange.
                    local = {
                        (x, y) for x, y in step(local, rule=rule)
                        if 1 <= x <= width and -age-1 <= y <= height-1
                    }
    return hole_reads, run_reads


def fifth_exchange_tail(rule: Rule) -> dict[int, int]:
    lasts = {}
    for width in range(1, 81):
        def evolve_run(state: set[Site], time: int) -> set[Site]:
            return {(x, y) for x, y in step(state, rule=rule) if 1 <= x <= width and -time <= y <= 4-time}

        state = {(x, 0) for x in range(1, width + 1)}
        for time in range(1, 6):
            state = evolve_run(state, time)
        variants = []
        for touches in product((False, True), repeat=2):
            ports = {(x, -1) for x, active in zip((0, width + 1), touches) if active}
            variants.append(evolve_run(state | ports, 6))
        for time in range(7, 20):
            variants = [evolve_run(v, time) for v in variants]
            if any(v != variants[0] for v in variants[1:]):
                lasts[width] = time
    return lasts


def check_wide_fifth_phases(rule: Rule) -> int:
    """Compare the stable phase formula with a five-line planar replay."""
    count = 0
    start = -23
    for width in range(24, 129):
        end = start + width - 1
        state = {(x, 0) for x in range(start, end + 1)}
        for t in range((width - 21) // 2 + 4):
            if t >= 9:
                cycles, phase = divmod(t - 1, 4)
                a = start + 1 + 4 * cycles
                b = end - 1 - 4 * cycles
                if b - a >= 20:
                    def interval(d: int) -> set[int]:
                        return set(range(a + d, b - d + 1))

                    def ends(d: int) -> set[int]:
                        return {a + d, b - d}

                    if rule is highlife_rule:
                        expected = (interval(-1), interval(1) | ends(-1), interval(-1), interval(2))
                    else:
                        outer = ends(-5) | ends(-4)
                        expected = (outer, interval(1) | outer, interval(0), ends(-1))
                    assert {x for x, y in state if y == 4 - t} == expected[phase]
                    count += 1
            state = {(x, y) for x, y in step(state, rule=rule)
                     if start <= x <= end and -t - 1 <= y <= 3 - t}
    return count


def check_sixth_seam_inputs(rule: Rule) -> None:
    high = rule is highlife_rule
    probe_age = 7 if high else 6
    center = {(x, 0) for x in range(1, 6)}
    for left, right in product((False, True), repeat=2):
        isolated = center
        state = center.copy()
        if left:
            state.update((x, 0) for x in range(-5, 0))
        if right:
            state.update((x, 0) for x in range(7, 12))
        for t in range(13):
            for x in range(1, 6):
                for depth in range(5):
                    site = (x, depth - t)
                    assert (site in state) == (site in isolated)
            if t == probe_age:
                for y in (5 - t, t - 5):
                    assert ((1, y) in state, (5, y) in state) == (high ^ left, high ^ right)
            state = step(state, rule=rule)
            isolated = step(isolated, rule=rule)
    late_age = 9 if high else 8
    asymmetric = {(x, 0) for x in (*range(-5, 0), *range(1, 5))}
    for _ in range(late_age):
        asymmetric = step(asymmetric, rule=rule)
    assert (0, 5 - late_age) in asymmetric


def check_sixth_separator(rule: Rule) -> int:
    rng = Random(9171)
    first_blank = 10 if rule is highlife_rule else 9
    count = 0
    for trial in range(60):
        width = 1 + trial % 23
        start = -13
        end = start + width - 1
        boundaries = (start - 1, end + 1)
        state = {(x, 0) for x in range(start - 17, end + 18)
                 if x not in boundaries and rng.randrange(7) < 1 + trial % 7}
        cropped = {(x, y) for x, y in state if start - 10 <= x <= end + 10}
        for t in range(21):
            if t >= first_blank:
                for x in boundaries:
                    assert (x, 5 - t) not in state
            if t >= 10:
                region = {(x, y) for x, y in state if start <= x <= end and -t <= y <= 5 - t}
                local = {(x, y) for x, y in cropped if start <= x <= end and -t <= y <= 5 - t}
                assert region == local
                cropped = local
                count += 6 * width
            state = step(state, rule=rule)
            cropped = step(cropped, rule=rule)
    return count


def check_seventh_separator(rule: Rule) -> int:
    rng = Random(712)
    high = rule is highlife_rule
    clock = 11 if high else 9
    witness = ((*range(-10, -5), *range(-4, 0), *range(1, 6)) if high
               else tuple(range(1, 8)))
    replayed = {(x, 0) for x in witness}
    for _ in range(clock - 1):
        replayed = step(replayed, rule=rule)
    assert (0, 6 - (clock - 1)) in replayed
    count = 0
    for trial in range(48):
        start = -15
        width = trial % 18 + 1
        end = start + width - 1
        guards = (start - 1, end + 1)
        state = {(x, 0) for x in range(start - 18, end + 19)
                 if x not in guards and rng.randrange(9) <= trial % 9}
        cropped = {(x, y) for x, y in state if start - clock <= x <= end + clock}
        for t in range(clock + 10):
            if t >= clock:
                assert all((x, 6 - t) not in state and (x, t - 6) not in state for x in guards)
                inside = {(x, y) for x, y in state if start <= x <= end and -t <= y <= 6 - t}
                cropped = {(x, y) for x, y in cropped if start <= x <= end and -t <= y <= 6 - t}
                assert inside == cropped
                count += width * 7
            state = step(state, rule=rule)
            cropped = step(cropped, rule=rule)
    return count


def check_wide_sixth_phases(rule: Rule) -> int:
    rng = Random(602)
    count = 0
    start = -21
    for width in (19, 20, 21, 27, 35, 62, 97):
        end = start + width - 1
        center = {(x, 0) for x in range(start, end + 1)}
        exterior = (*range(start - 10, start - 1), *range(end + 2, end + 11))
        for trial in range(12):
            isolated = center
            state = center | {(x, 0) for x in exterior if rng.randrange(11) <= trial}
            for t in range(width // 2 + 16):
                if t >= 10 and width >= 20:
                    same = lambda s: {(x, y) for x, y in s if start <= x <= end and -t <= y <= 5 - t}
                    assert same(isolated) == same(state)
                    count += 1
                if t >= 9:
                    cycles, phase = divmod(t - 1, 4)
                    a = start + 1 + 4 * cycles
                    b = end - 1 - 4 * cycles
                    if b - a >= 16:
                        def span(d: int) -> set[int]:
                            return set(range(a + d, b - d + 1))

                        def tips(*offsets: int) -> set[int]:
                            return {x for d in offsets for x in (a + d, b - d)}

                        if rule is highlife_rule:
                            phases = (span(-1), tips(-1), span(1) | tips(-1), tips(-2))
                        else:
                            phases = (tips(-6, -5, -4), tips(-6, -3), span(1) | tips(-5, -4), tips(-1))
                        assert {x for x, y in isolated if y == 5 - t} == phases[phase]
                state = {(x, y) for x, y in step(state, rule=rule) if -t-1 <= y <= 4-t}
                isolated = {(x, y) for x, y in step(isolated, rule=rule) if -t-1 <= y <= 4-t}
    return count


def check_eroded_input_language() -> int:
    count = 0
    for mask in range(1 << 13):
        row = {i for i in range(13) if mask & (1 << i)}
        dilation = {i + offset for i in row for offset in (-1, 0, 1)}
        recovered = {i for i in dilation if i - 1 in dilation and i + 1 in dilation}
        word = format(mask, "013b")
        allowed = "101" not in word and "1001" not in word
        assert (recovered == row) == allowed
        count += allowed
    assert count == 798
    return count


def check_eighth_highlife_witness() -> None:
    seed = {(x, 0) for x in (*range(-11, -6), *range(-4, 0), *range(2, 14))}
    assert (0, 0) not in seed
    for _ in range(14):
        seed = step(seed, rule=highlife_rule)
    assert (0, -7) in seed and (0, 7) in seed


def check_wide_seventh_phases(rule: Rule) -> tuple[int, int, int]:
    rng = Random(713)
    separated = phases = terminals = 0
    start = -23
    high = rule is highlife_rule

    def advance(state: set[Site], age: int) -> set[Site]:
        return {(x, y) for x, y in step(state, rule=rule) if -age <= y <= 6 - age}

    for width in (21, 22, 23, 35, 62, 97):
        end = start + width - 1
        seed = {(x, 0) for x in range(start, end + 1)}
        last_cycle = max(0, width - 19) // 8
        skipped = 4 * max(0, last_cycle - 3)
        shortened = {(x, 0) for x in range(start + skipped, end - skipped + 1)}
        exterior = (*range(start - 11, start - 1), *range(end + 2, end + 12))
        alternatives = [
            seed | {(x, 0) for x in exterior if rng.getrandbits(1)}
            for _ in range(4)
        ]
        isolated = seed
        for t in range(1, width // 2 + 19):
            isolated = advance(isolated, t)
            alternatives = [advance(state, t) for state in alternatives]
            if t > skipped:
                shortened = advance(shortened, t - skipped)
            if width >= 22 and t >= 11:
                expected = {(x, y) for x, y in isolated if start <= x <= end}
                for alternative in alternatives:
                    assert {(x, y) for x, y in alternative if start <= x <= end} == expected
                    separated += 1
            if skipped and t >= 4 * last_cycle + 1:
                assert {(x, y + skipped) for x, y in isolated} == shortened
                terminals += 1
            cycle, phase = divmod(t - 1, 4)
            a = start + 1 + 4 * cycle
            b = end - 1 - 4 * cycle
            if b - a < 16:
                continue

            def span(d: int) -> set[int]:
                return set(range(a + d, b - d + 1))

            def tips(*offsets: int) -> set[int]:
                return {x for d in offsets for x in (a + d, b - d)}

            if cycle == 0:
                table = (set(), set(), span(2), tips(0))
            elif not high:
                table = (tips(-5, -4), tips(-6, -3), span(2) | tips(-6, -3), tips(-5, -4, 0))
            elif cycle == 1:
                table = (span(-1) | tips(-5, -4), tips(-6, -3, -2),
                         span(2) | tips(-6, -3, -1, 0), tips(-5, -4, -3))
            else:
                table = (span(-1) | (tips(-8) if cycle == 2 else set()), tips(-2),
                         span(2) | tips(-2, -1, 0), set())
            assert {x for x, y in isolated if y == 6 - t} == table[phase]
            phases += 1
    return separated, phases, terminals


def check_ninth_life_separator() -> int:
    witness = {(x, 0) for x in (*range(-9, -6), *range(-5, 0), *range(1, 5), *range(6, 13))}
    for _ in range(13):
        witness = step(witness, rule=local_rule)
    assert (0, -5) in witness and (0, 5) in witness

    rng = Random(715)
    count = 0
    for trial in range(36):
        start, width = -9, 1 + trial % 17
        end = start + width - 1
        guards = (start - 1, end + 1)
        initial = {(x, 0) for x in range(start - 20, end + 21)
                   if x not in guards and rng.randrange(10) <= trial % 10}
        full = initial
        for age in range(24):
            if age == 14:
                cut = {(x, y) for x, y in full if start <= x <= end and -age <= y <= 8 - age}
            if age >= 14:
                observed = {(x, y) for x, y in full if start <= x <= end and -age <= y <= 8 - age}
                assert observed == cut
                assert all((x, y) not in full for x in guards
                           for y in (*range(-age, -age + 9), *range(age - 8, age + 1)))
                count += 9 * width
                next_age = age + 1
                cut = {(x, y) for x, y in step(cut, rule=local_rule)
                       if start <= x <= end and -next_age <= y <= 8 - next_age}
            full = step(full, rule=local_rule)
    return count


def check_ninth_isolated_phases(rule: Rule) -> tuple[int, int]:
    high = rule is highlife_rule
    low = -19
    phase_checks = terminal_checks = 0

    def band_step(state: set[Site], age: int) -> set[Site]:
        return {(x, y) for x, y in step(state, rule=rule) if -age <= y <= 8 - age}

    for width in (35, 51, 61, 75, 94, 137):
        upper = low + width - 1
        cycles = (width - 19) // 8
        retain = min(cycles, 3 + (cycles + 1) % 2)
        skipped = 4 * (cycles - retain)
        state = {(x, 0) for x in range(low, upper + 1)}
        trimmed = {(x, 0) for x in range(low + skipped, upper - skipped + 1)}
        for age in range(1, 4 * (cycles + 1) + 25):
            state = band_step(state, age)
            if age > skipped:
                trimmed = band_step(trimmed, age - skipped)
            if age >= 4 * cycles + 1:
                assert {(x, y + skipped) for x, y in state} == trimmed
                terminal_checks += 1

            n, phase = divmod(age - 1, 4)
            left, right = low + 1 + 4 * n, upper - 1 - 4 * n
            if n < 3 or right - left < 16:
                continue
            if high:
                middle = phase
                offsets = ((), (-1,), (-2, -1, 0), (-3,))[phase]
            else:
                odd = n % 2 == 1
                middle = (phase if phase < 3 else None) if odd else (3 if phase == 3 else None)
                offsets = ((-9, -6, -5), (), (), (-4, -3, -2))[phase]
            wanted = {p for d in offsets for p in (left + d, right - d)}
            if middle is not None:
                wanted.update(range(left + middle, right - middle + 1))
            assert {x for x, y in state if y == 8 - age} == wanted
            phase_checks += 1
    return phase_checks, terminal_checks


def check_ninth_exterior(rule: Rule) -> int:
    rng = Random(713)
    checked = 0
    for width in (34, 51, 77):
        a = -11
        isolated = {(x, 0) for x in range(a, a + width)}
        reach = (*range(a - 17, a - 1), *range(a + width + 1, a + width + 17))
        variants = [isolated | {(x, 0) for x in reach if rng.getrandbits(1)} for _ in range(6)]
        for age in range(1, 27):
            isolated = step(isolated, rule=rule)
            variants = [step(seed, rule=rule) for seed in variants]
            if age < 17:
                continue
            def pick(grid: set[Site]) -> set[Site]:
                return {(x, y) for x, y in grid if a <= x < a + width and abs(y) == age - 8}
            expected = pick(isolated)
            assert all(pick(seed) == expected for seed in variants)
            checked += len(variants) * 2 * width
    return checked


def check_uniform_block_impulse(rule: Rule) -> int:
    high = rule is highlife_rule
    origin, horizon = -11, 28
    plane = {(x, origin) for x in range(-36, 37)}
    checked = 0
    for age in range(horizon + 1):
        rounds, phase = divmod(age, 2)
        for y in range(origin - age - 2, origin + age + 3):
            block, remainder = divmod(y - origin + age, 4)
            open_level = remainder < (3 if phase else 1)
            active = 0 <= block <= rounds if high else block >= 0 and (block & rounds) == block
            expected = open_level and active
            for x in (-3, 0, 5):
                assert ((x, y) in plane) == expected
                checked += 1
        plane = step(plane, rule=rule)
    return checked


def check_stripe_triplets(rule: Rule) -> int:
    reads = 0
    for lane, (lo, hi) in product(range(2), ((-3, -2), (0, 0), (1, 4))):
        plane = {
            (x, 4 * block + delta)
            for x in range(-13, 14) if x % 2 == lane
            for block in range(lo, hi + 1)
            for delta in (-1, 0, 1)
        }
        for age in range(10):
            for x, y in product(range(-4, 5), range(-21, 22)):
                if age == 0:
                    block, level = divmod(y + 1, 4)
                    expected = x % 2 == lane and level < 3 and lo <= block <= hi
                elif rule is highlife_rule:
                    rounds, phase = divmod(age - 1, 2)
                    block, level = divmod(y + age - 1, 4)
                    expected = level < (3 if phase else 1) and lo <= block <= hi + rounds
                else:
                    block, level = divmod(y, 4)
                    expected = age == 1 and x % 2 == lane and level == 0 and lo <= block <= hi
                assert ((x, y) in plane) == expected
                reads += 1
            if age < 9:
                plane = step(plane, rule=rule)
    return reads


def check_stripe_oscillator() -> int:
    def cell(x: int, y: int, phase: int, mask: int) -> bool:
        block, level = divmod(y, 4)
        label = -2 <= block < 2 and bool(mask & (1 << (block + 2)))
        full = 1 if phase else 3
        chosen = 2 if phase else 1
        opposite = 3 if phase else 2
        return level == full or (level == chosen and x % 2 == label) or (
            level == opposite and x % 2 != label
        )

    reads = 0
    for mask in range(16):
        plane = {(x, y) for x, y in product(range(-9, 10), range(-17, 18)) if cell(x, y, 0, mask)}
        for age in range(6):
            for x, y in product(range(-4, 5), range(-12, 13)):
                assert ((x, y) in plane) == cell(x, y, age % 2, mask)
                reads += 1
            if age < 5:
                plane = step(plane, rule=highlife_rule)
    return reads


def check_oscillator_signal() -> int:
    def cell(x: int, y: int, phase: int, label: bool) -> bool:
        level = y % 4
        chosen = 2 if phase else 1
        full = 1 if phase else 3
        return level == full or (level == chosen and x % 2 == label) or (
            level == chosen + 1 and x % 2 != label
        )

    def edge(x: int, n: int, send: bool, label: bool) -> bool:
        if not send:
            return cell(x, n, n % 2, label)
        level = n % 4
        return level in (0, 3) or (level == 1 and x % 2 != label)

    reads = 0
    for mask in range(8):
        def label(block: int) -> bool:
            return bool(mask & (1 << (block % 3)))

        for send in (False, True):
            plane = {
                (x, y) for x, y in product(range(-13, 14), range(-25, 26))
                if (y == 0 and send) or cell(x, y, int(y < 0), label(y // 4))
            }
            for n in range(13):
                for x, side in product(range(-1, 2), (-1, 1)):
                    front_label = label(n // 4) if side == 1 else not label(-(n // 4) - 1)
                    exterior_label = label((n + 1) // 4) if side == 1 else not label(-((n + 1) // 4) - 1)
                    assert ((x, side * n) in plane) == edge(x, n, send, front_label)
                    assert ((x, side * (n + 1)) in plane) == cell(x, n + 1, n % 2, exterior_label)
                    reads += 2
                if n < 12:
                    plane = step(plane, rule=highlife_rule)
    return reads


def check_overlapping_oscillator_signals() -> int:
    reads = 0
    for mask, first_bit in product(range(8), (False, True)):
        packets = ((0, 4, first_bit, 0), (4, 3, False, 1), (7, 0, True, 0))
        plane = set()
        for x, y in product(range(-4, 6), range(11)):
            requested = set()
            for origin, time, bit, offset in packets:
                if not origin <= y <= origin + 2 * time:
                    continue
                index, level = divmod(y - origin, 4)
                label = bool(mask & (1 << ((index + offset) % 3)))
                requested.add(
                    (level == 3) or (level == 1 and x % 2 == label)
                    or (level == 2 and x % 2 != label) or (y == origin and bit)
                )
            assert len(requested) <= 1
            if True in requested:
                plane.add((x, y))
        for age in range(5):
            for origin, time, bit, offset in packets:
                if time != age:
                    continue
                block, level = divmod(time, 4)
                label = bool(mask & (1 << ((block + offset) % 3)))
                lane = 0 if level == 0 else int(label ^ (level == 2))
                actual = (lane, origin + time) in plane
                assert (actual ^ (level in (1, 2))) == bit
                reads += 1
            if age < 4:
                plane = step(plane, rule=highlife_rule)
    return reads


def receiver_preimage_profiles() -> set[int]:
    outcomes = set()
    for mask in range(256):
        initial = {
            (x, y) for x, y in product(range(-1, 3), range(-2, 2))
            if mask & (1 << (2 * (y + 2) + x % 2))
        }
        later = step(initial, rule=highlife_rule)
        observed = (
            (0, -1) in initial, (1, -1) in later,
            (0, 0) in initial, (1, 0) in initial, (0, 0) in later, (1, 0) in later,
        )
        outcomes.add(sum(bit << i for i, bit in enumerate(observed)))
    return outcomes


def pinned_receiver_profiles() -> list[tuple[bool, bool]]:
    pattern = 0xE8E5B393D
    results = []
    for first, second in product((False, True), repeat=2):
        def value(x, y):
            bit = 2 * (y + 8) + x % 2
            if bit == 8:
                return first
            if bit == 25:
                return second
            return bool(pattern & (1 << bit))

        plane = {(x, y) for x, y in product(range(-8, 10), range(-8, 10)) if value(x, y)}
        for _ in range(8):
            plane = step(plane, rule=highlife_rule)
        results.append(((0, 0) in plane, (1, 1) in plane))
    return results


def check_ninth_run_expiry(rule: Rule) -> int:
    rng = Random(716)
    reads = 0
    for width in (1, 2, 5, 11, 20, 29):
        a = -13
        run = {(x, 0) for x in range(a, a + width)}
        exterior = (*range(a - 17, a - 1), *range(a + width + 1, a + width + 17))
        # The guards remain dead initially even when the exterior differs.
        seeds = [run, run | {(x, 0) for x in exterior if rng.getrandbits(1)}]
        for plane in seeds:
            for age in range(1, 139):
                plane = step(plane, rule=rule)
                if age >= 135:
                    for x in range(a, a + width):
                        assert (x, 8 - age) not in plane and (x, age - 8) not in plane
                        reads += 2
    return reads


def check_ninth_highlife_witness() -> None:
    seed = {(x, 0) for x in (*range(-13, -1), *range(1, 5), *range(7, 12))}
    assert (0, 0) not in seed
    for _ in range(16):
        seed = step(seed, rule=highlife_rule)
    assert (0, -8) in seed and (0, 8) in seed


def check_wide_eighth_phases(rule: Rule) -> tuple[int, int]:
    rng = Random(714)
    high = rule is highlife_rule
    start = -19
    isolated_reads = phase_reads = 0

    def advance(state: set[Site], age: int) -> set[Site]:
        return {(x, y) for x, y in step(state, rule=rule) if -age <= y <= 7 - age}

    for width in (29, 30, 31, 46, 61, 95):
        last = start + width - 1
        isolated = {(x, 0) for x in range(start, last + 1)}
        exterior = (*range(start - 15, start - 1), *range(last + 2, last + 16))
        variants = [isolated | {(x, 0) for x in exterior if rng.getrandbits(1)} for _ in range(4)]
        for t in range(1, width // 2 + 22):
            isolated = advance(isolated, t)
            variants = [advance(state, t) for state in variants]
            if width >= 30 and t >= 15:
                expected = {(x, y) for x, y in isolated if start <= x <= last}
                assert all({(x, y) for x, y in state if start <= x <= last} == expected
                           for state in variants)
                isolated_reads += len(variants)
            cycle, phase = divmod(t - 1, 4)
            a, b = start + 1 + 4 * cycle, last - 1 - 4 * cycle
            if b - a < 16 or cycle < 3:
                continue
            offsets = ((), (-1,), (-2, -1), ()) if high else (
                (-5, -4), (-3,), (-4, -3, -2), (-2, 1)
            )
            assert {x for x, y in isolated if y == 7 - t} == {
                x for d in offsets[phase] for x in (a + d, b - d)
            }
            phase_reads += 1
    return isolated_reads, phase_reads


def local_degree(period: int, rule: Rule) -> int:
    neighbors = [(dx % period, dy) for dx, dy in MOORE_OFFSETS]
    coordinates = sorted({(0, 0), *neighbors})
    bits = {site: 1 << i for i, site in enumerate(coordinates)}
    coefficients = [
        rule(bool(mask & bits[0, 0]), sum(bool(mask & bits[site]) for site in neighbors))
        for mask in range(1 << len(bits))
    ]
    for bit in bits.values():
        for mask in range(len(coefficients)):
            if mask & bit:
                coefficients[mask] ^= coefficients[mask ^ bit]
    return max(mask.bit_count() for mask, nonzero in enumerate(coefficients) if nonzero)


def assignment_masks(slots: int) -> list[int]:
    """Pack the truth table of each input slot into bits of an integer."""
    byte_count = 1 << (slots - 3)
    masks = [int.from_bytes(bytes([pattern]) * byte_count, "little") for pattern in (0xAA, 0xCC, 0xF0)]
    for slot in range(3, slots):
        half = 1 << (slot - 3)
        block = bytes(half) + b"\xff" * half
        masks.append(int.from_bytes(block * (byte_count // len(block)), "little"))
    return masks


def iterated_degree(period: int, time: int, high: bool) -> int:
    """Measure a bounded local cone using packed truth tables."""
    slots = period * (2 * time + 1)
    variables = assignment_masks(slots)
    ones = (1 << (1 << slots)) - 1
    rows = [variables[start:start + period] for start in range(0, slots, period)]
    for _ in range(time):
        next_rows = []
        for y in range(1, len(rows) - 1):
            row = []
            for x in range(period):
                low, two, four, eight = 0, 0, 0, 0
                for dx, dy in MOORE_OFFSETS:
                    carry = rows[y + dy][(x + dx) % period]
                    carry, low = carry & low, carry ^ low
                    carry, two = carry & two, carry ^ two
                    carry, four = carry & four, carry ^ four
                    eight ^= carry
                center = rows[y][x]
                alive = (low | center) & two & (ones ^ four) & (ones ^ eight)
                if high:
                    alive |= (ones ^ low) & two & four & (ones ^ eight) & (ones ^ center)
                row.append(alive)
            next_rows.append(row)
        rows = next_rows

    coefficients = rows[0][0]
    for slot, mask in enumerate(variables):
        coefficients ^= (coefficients << (1 << slot)) & mask
    return max(
        (8 * byte_id + bit).bit_count()
        for byte_id, byte in enumerate(coefficients.to_bytes(1 << (slots - 3), "little"))
        for bit in range(8)
        if byte >> bit & 1
    )


if __name__ == "__main__":
    check_fifth_disagreement_and_crossing()
    print(f"HighLife: {check_stripe_oscillator()} cells of oriented blocks matched direct planar replay")
    print(f"HighLife: {check_oscillator_signal()} signal edge and exterior cells matched direct planar replay")
    print(f"HighLife: {check_overlapping_oscillator_signals()} receivers shared initial rows in direct planar replay")
    print(f"HighLife: {len(receiver_preimage_profiles())} of 64 receiver profiles realized by local planar replay")
    print(f"HighLife: pinned age-eight receiver pairs {pinned_receiver_profiles()}")
    periods = (1, 2, 3, 5, 8)
    for rule, expected in ((local_rule, (3, 5, 8, 8, 8)), (highlife_rule, (2, 4, 6, 6, 6))):
        print(f"{rule.__name__}: {check_stripe_triplets(rule)} alternating-column triplet reads "
              "matched direct planar replay")
        degrees = []
        arrival_reads = 0
        for period in periods:
            compare_plane(period, rule, 12)
            arrival_reads += compare_arrival(period, rule, 8)
            degrees.append(local_degree(period, rule))
        assert tuple(degrees) == expected
        print(f"{rule.__name__}: {list(zip(periods, degrees))}, 12 matching generations, "
              f"{arrival_reads} matching half-plane boundary and exterior reads")
        trail_reads = sum(
            compare_trail(period, tuple(x for x in range(period) if mask >> x & 1), rule, 12)
            for period in range(1, 8)
            for mask in range(1 << period)
        )
        trail_reads += compare_trail(65, (0,), rule, 40)
        trail_reads += compare_trail(65, (3, 3, 7, 18, 54), rule, 40)
        print(f"{rule.__name__}: {trail_reads} reads for each of the second through fourth lines "
              "matched direct cyclic updates")
        print(f"{rule.__name__}: {check_fifth_separators(rule)} fifth-line piece and guard reads "
              "matched uncropped plane evolution")
        holes, runs = check_fifth_run_exchange(rule)
        print(f"{rule.__name__}: {holes} one-time hole reads and {runs} run reads "
              "matched uncropped plane evolution")
        tail = fifth_exchange_tail(rule)
        assert tail == {5: 9, 7: 11}
        print(f"{rule.__name__}: last post-exchange differences by width in the bounded experiment: {tail}")
        phases = check_wide_fifth_phases(rule)
        assert phases == 2208
        print(f"{rule.__name__}: {phases} wide-run fifth-line snapshots matched the phase formula")
        check_sixth_seam_inputs(rule)
        print(f"{rule.__name__}: 1300 five-line cells matched the isolated run, and sixth-line endpoints "
              "distinguished all four exterior choices on both sides")
        separator = check_sixth_separator(rule)
        print(f"{rule.__name__}: {separator} six-line cells matched the generation-ten cut with clipped input")
        wide = check_wide_sixth_phases(rule)
        print(f"{rule.__name__}: {wide} six-line snapshots matched the isolated run, including terminal stages")
        seventh = check_seventh_separator(rule)
        print(f"{rule.__name__}: {seventh} seven-line cells matched the compiled cut, with a sharp preceding witness")
        separated, phases, terminals = check_wide_seventh_phases(rule)
        print(f"{rule.__name__}: {separated} isolated seven-line snapshots, "
              f"{phases} direct phases and {terminals} terminal reductions matched planar replay")
        isolated, phases = check_wide_eighth_phases(rule)
        print(f"{rule.__name__}: {isolated} eight-line isolated windows and {phases} stable phases "
              "matched planar replay")
    print(f"{check_eroded_input_language()} valid 13-bit inputs matched erosion of their dilations")
    check_eighth_highlife_witness()
    print("HighLife: a seed hole was live on both eighth moving lines at generation fourteen")
    print(f"Life: {check_ninth_life_separator()} ninth-line cut cell reads matched full replay")
    for rule in (local_rule, highlife_rule):
        print(f"{rule.__name__}: {check_ninth_run_expiry(rule)} late ninth-line cells matched the empty readout")
        wide, terminal = check_ninth_isolated_phases(rule)
        print(f"{rule.__name__}: {wide} ninth-line wide phases and {terminal} trimmed bands matched planar replay")
        print(f"{rule.__name__}: {check_ninth_exterior(rule)} ninth-line reads matched across different exteriors")
        print(f"{rule.__name__}: {check_uniform_block_impulse(rule)} full-row formula reads matched the planar reference")
    check_ninth_highlife_witness()
    print("HighLife: a seed hole was live on both ninth moving lines at generation sixteen")
    for period, life, highlife in (
        (2, [5, 10, 13, 17, 22], [4, 9, 13, 17, 21]),
        (3, [8, 15, 20], [6, 15, 20]),
        (4, [8, 19], [6, 19]),
        (5, [8, 24], [6, 24]),
    ):
        measured = [
            [iterated_degree(period, time, high) for time in range(1, len(life) + 1)]
            for high in (False, True)
        ]
        assert measured == [life, highlife]
        print(f"period {period}, degree by generation: Life {life}, HighLife {highlife}")
