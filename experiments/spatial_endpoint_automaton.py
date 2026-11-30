"""Generate and minimize the right-to-left recognizer of a one-step public snapshot."""

import argparse
from itertools import product

from corner_feedback import RULES
from cvlab.life import Rule
from four_slot_chain import EAST_REPRESENTATIVE, SEEDS, local_step, west_message
from spatial_endpoint_cube import follow


def sample_columns(rule: Rule) -> list[list[tuple[int, int]]]:
    return [[(local_step(rule, seed, drive, 0, raw) // 4, west_message(seed & 7))
             for seed, drive in product(SEEDS, (0, 1))] for raw in EAST_REPRESENTATIVE]


def mask_columns(samples: list[list[tuple[int, int]]]) -> list[list[int]]:
    columns = []
    for sample in samples:
        masks = [0] * 128
        for label, outgoing in sample:
            masks[label] |= 1 << outgoing
        columns.append(masks)
    return columns


def reachable_masks(columns: list[list[int]]) -> tuple[list[int], dict[int, tuple[int, ...]]]:
    masks = [1]
    prefixes = {1: ()}
    rows = list(map(list, zip(*columns, strict=True)))
    for current in masks:
        for label, row in enumerate(rows):
            after = follow(row, current)
            if after not in prefixes:
                masks.append(after)
                prefixes[after] = prefixes[current] + (label,)
    return masks, prefixes


def stable_codes(columns: list[list[int]], masks: list[int]) -> dict[int, int]:
    rows = list(map(list, zip(*columns, strict=True)))
    codes = {mask: int(bool(mask)) for mask in masks}
    while True:
        keys = {}
        refined = {mask: keys.setdefault((codes[mask], tuple(codes[follow(row, mask)] for row in rows)), len(keys))
                   for mask in masks}
        if len(keys) == len(set(codes.values())):
            return refined
        codes = refined


def separating_word(left: list[list[int]], right: list[list[int]]) -> tuple[int, ...] | None:
    states = [(1, 1)]
    paths = {(1, 1): ()}
    rows = list(zip(zip(*left, strict=True), zip(*right, strict=True), strict=True))
    for a, b in states:
        if bool(a) != bool(b):
            return paths[a, b]
        for label, (left_row, right_row) in enumerate(rows):
            after = follow(list(left_row), a), follow(list(right_row), b)
            if after not in paths:
                states.append(after)
                paths[after] = paths[a, b] + (label,)
    return None


def experiment() -> None:
    all_columns = []
    for name, _, rule in RULES:
        columns = mask_columns(sample_columns(rule))
        all_columns.append(columns)
        masks, _ = reachable_masks(columns)
        classes = stable_codes(columns, masks)
        print(f"{name}: {len(masks)} reachable masks, {len(set(classes.values()))} behavioral classes.")
    word = separating_word(*all_columns)
    if word is not None:
        print(f"Shortest spatial separation, reported left to right: {list(reversed(word))}.")


def distinguishing_probes(columns: list[list[int]], representatives: list[int]) -> list[tuple[int, ...]]:
    rows = list(map(list, zip(*columns, strict=True)))
    active = [label for label, row in enumerate(rows) if any(row)]
    words = [()] + [(label,) for label in active] + list(product(active, repeat=2))
    answers = {}
    for word in words:
        result = []
        for initial in representatives:
            mask = initial
            for label in word:
                mask = follow(rows[label], mask)
            result.append(bool(mask))
        answers[word] = tuple(result)
    collected = []
    signatures: list[tuple[bool, ...]] = [()] * len(representatives)
    while len(set(signatures)) < len(representatives):
        word = max(words, key=lambda probe: len(set(zip(signatures, answers[probe], strict=True))))
        split = [prior + (value,) for prior, value in zip(signatures, answers[word], strict=True)]
        assert len(set(split)) > len(set(signatures))
        collected.append(word)
        signatures = split
        words.remove(word)
    return collected


def grouped_list(values: list[str], opener: str, closer: str, width: int) -> str:
    lines = [", ".join(values[i:i + width]) for i in range(0, len(values), width)]
    return opener + ",\n    ".join(lines) + closer


def lean_data() -> None:
    print("import CVLab.SpatialEndpointTable\n\nnamespace CVLab\n")
    print("set_option maxRecDepth 18000\nset_option maxHeartbeats 90000000\n")
    for _, lean, rule in RULES:
        samples = sample_columns(rule)
        columns = mask_columns(samples)
        print(f"private def {lean}SpatialSamples : Array (List SpatialSample) :=")
        samples_lean = [grouped_list([f"({label},{msg})" for label, msg in column], "[", "]", 12)
                        for column in samples]
        print("  #[" + ",\n   ".join(samples_lean) + "]\n")
        print(f"def {lean}SpatialTable : Array (Array Nat) :=")
        columns_lean = [grouped_list(list(map(str, column)), "#[", "]", 24) for column in columns]
        print("  #[" + ",\n   ".join(columns_lean) + "]\n")
        print(f"private theorem {lean}SpatialSamples_correct : ∀ i : Fin 6,")
        print(f"    spatialSamples {lean} fourSlotSeeds i = {lean}SpatialSamples[i.val]! := by decide +kernel\n")
        print(f"private theorem {lean}SpatialTable_assembled : ∀ i : Fin 6,")
        print(f"    (List.finRange 128).map (fun label => BoundaryMachine.packStateSet")
        print(f"      (selectSpatialSamples {lean}SpatialSamples[i.val]! label)) =")
        print(f"    (List.finRange 128).map (fun label => spatialTableGet {lean}SpatialTable label i) := by decide +kernel\n")
        print(f"theorem {lean}SpatialTable_exact : ∀ label incoming,")
        print(f"    spatialLocalRow {lean} fourSlotSeeds label incoming = spatialTableGet {lean}SpatialTable label incoming :=")
        print(f"  spatialTable_matches {lean} fourSlotSeeds _ _ {lean}SpatialSamples_correct {lean}SpatialTable_assembled\n")
    print("end CVLab")


def lean_recognizers() -> None:
    print("import CVLab.SpatialEndpointRecognizer\n\nnamespace CVLab\n")
    print("open BoundaryMachine\nset_option maxRecDepth 18000\nset_option maxHeartbeats 90000000\n")
    for _, lean, rule in RULES:
        columns = mask_columns(sample_columns(rule))
        active = [label for label, row in enumerate(zip(*columns, strict=True)) if any(row)]
        masks, paths = reachable_masks(columns)
        classes = stable_codes(columns, masks)
        count = len(set(classes.values()))
        representatives = [next(mask for mask in masks if classes[mask] == code) for code in range(count)]
        lookup = [classes.get(mask, 0) for mask in range(64)]
        enters = [paths[seed] for seed in representatives]
        probes = distinguishing_probes(columns, representatives)
        print(f"def {lean}SpatialCompression : SpatialCompression {count} where")
        print("  masks := " + str(masks))
        print("  letters := " + str(active))
        print("  representatives := #" + str(representatives))
        print("  lookup := " + grouped_list(list(map(str, lookup)), "#[", "]", 24))
        print(f"\nprivate def {lean}SpatialPrefixes : Array (List (Fin 128)) :=")
        print("  " + grouped_list([str(list(past)) for past in enters], "#[", "]", 8))
        print(f"\nprivate def {lean}SpatialProbes : List (List (Fin 128)) :=")
        print("  " + grouped_list([str(list(probe)) for probe in probes], "[", "]", 8))
        print(f"\nprivate theorem {lean}SpatialVerified : {lean}SpatialCompression.verify {lean}SpatialTable = true := by")
        print("  decide +kernel\n")
        print(f"theorem {lean}_spatial_recognizer_exact (word : List (Fin 128)) :")
        print(f"    let model := {lean}SpatialCompression.automaton {lean}SpatialTable")
        print(f"    model.emit (model.run ({lean}SpatialCompression.classify 1) word) = true ↔ SpatialRightReading {lean} word :=\n"
              f"  {lean}SpatialCompression.correct {lean} ({'Or.inl rfl' if lean == 'life' else 'Or.inr rfl'})"
              f" {lean}SpatialVerified word\n")
        print(f"private theorem {lean}SpatialProfilesDistinct :")
        print(f"    ((List.finRange {count}).map (fun i => recognitionProfiles ({lean}SpatialCompression.automaton {lean}SpatialTable)")
        print(f"      ({lean}SpatialCompression.classify 1) {lean}SpatialProbes {lean}SpatialPrefixes[i.val]!)).Nodup := by")
        print("  decide +kernel\n")
        print(f"theorem {lean}_spatial_minimum (model : BoundaryMachine (Fin states) (Fin 128) Bool) (start : Fin states)")
        print(f"    (exactLanguage : ∀ word, model.emit (model.run start word) = true ↔ SpatialRightReading {lean} word) :")
        print(f"    {count} ≤ states := by")
        print(f"  refine recognition_lower_bound_of_profiles ({lean}SpatialCompression.automaton {lean}SpatialTable)")
        print(f"    ({lean}SpatialCompression.classify 1) (fun i => {lean}SpatialPrefixes[i.val]!) {lean}SpatialProbes")
        print(f"    {lean}SpatialProfilesDistinct model start ?_")
        print(f"  intro word; exact Bool.eq_iff_iff.mpr ((exactLanguage word).trans ({lean}_spatial_recognizer_exact word).symm)\n")
    print("end CVLab")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--lean", action="store_true", help="generate the physical-transition certificates")
    modes.add_argument("--lean-recognizers", action="store_true", help="generate the quotient and minimality certificates")
    args = parser.parse_args()
    if args.lean:
        lean_data()
    elif args.lean_recognizers:
        lean_recognizers()
    else:
        experiment()
