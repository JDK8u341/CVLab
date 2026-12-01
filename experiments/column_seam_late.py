"""Replay the two-step distance-one tests on the free plane."""

import argparse
from random import Random

from cvlab.life import highlife_rule, local_rule, step

from column_seam_probes import sample_output, seam_lanes
from contiguous_seam_codes import signature


PROBES = (8195, 1090, 4352, 224, 4228, 322, 196)
OFF_COLUMN = [(x, y) for x in (-1, 1, 2, 3) for y in range(-2, 3)]


def response(rule, mask: int, word: int) -> bool:
    outside = {p for i, p in enumerate(OFF_COLUMN) if mask >> i & 1}
    seam = {(0, i - 2) for i in range(5) if word >> i & 1}
    age_one = step(seam | outside, rule=rule)
    return (1, 0) in step(age_one, rule=rule)


def later_probes(time: int, high: bool, samples: int) -> tuple[int, list[int]]:
    side = 2 * time + 1
    count = 1 << side
    lanes = seam_lanes(side)
    regions = [(1 << count) - 1]
    rng = Random(258)
    probes = []
    rule = highlife_rule if high else local_rule
    for trial in range(samples):
        pattern = rng.getrandbits(side * (side - 1))
        output = sample_output(time, high, lanes, pattern, column=1)
        divided = [
            child for region in regions for child in (region & output, region ^ (region & output)) if child
        ]
        if len(divided) > len(regions):
            regions = divided
            probes.append(pattern)
            exterior = {
                (x, y) for x in range(side) if x != 1 for y in range(side)
                if pattern >> ((x - (x > 1)) * side + y) & 1
            }
            for word in (0, count - 1, trial * 258 % count):
                state = exterior | {(1, y) for y in range(side) if word >> y & 1}
                for _ in range(time):
                    state = step(state, rule=rule)
                assert ((time, time) in state) == (output >> word & 1)
        if len(regions) == count:
            break
    return len(regions), probes


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=2, choices=range(2, 7))
    parser.add_argument("--samples", type=int, default=5000)
    parser.add_argument("--three-step-data", action="store_true")
    args = parser.parse_args()
    if args.samples < 1:
        parser.error("--samples must be positive")
    if args.three_step_data:
        for high in (False, True):
            observed, probes = later_probes(3, high, args.samples)
            assert observed == 128
            print(probes)
        return
    counts = [signature(3, word) for word in range(32)]
    assert counts[13] == counts[22]
    for rule in (local_rule, highlife_rule):
        for mask in (0, *(1 << i for i in range(20))):
            outputs = {}
            for word, count in enumerate(counts):
                live = response(rule, mask, word)
                assert count not in outputs or outputs[count] == live
                outputs[count] = live
        assert not response(rule, 5, 13)
        assert response(rule, 5, 22)
        assert len({tuple(response(rule, p, w) for p in PROBES) for w in range(32)}) == 32
        print(f"{rule.__name__}: minimal two-cell counterexample and 32 distinct columns")
        for time in range(3, args.through + 1):
            observed, probes = later_probes(time, rule is highlife_rule, args.samples)
            print(f"  generation {time}: {observed}/{1 << (2*time+1)} columns with {len(probes)} probes")


if __name__ == "__main__":
    main()
