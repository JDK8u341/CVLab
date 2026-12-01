"""Generate Lean replay and separation certificates from local seam probes."""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import os
from pathlib import Path
import re
import subprocess

from column_seam_probes import search
from contiguous_seam_codes import signature


RULES = {"life": False, "highlife": True}
OPTIONS = "set_option maxRecDepth 50000 in\nset_option maxHeartbeats 0 in"
ROOT = Path(__file__).resolve().parents[1]


def lean_list(values) -> str:
    return "[" + ",\n   ".join(str(value) for value in values) + "]"


def response_regions(responses: list[int], active: int) -> list[int]:
    regions = [active]
    for response in responses:
        regions = [
            part
            for region in regions
            for part in (region & response, region ^ (region & response))
            if part
        ]
    return regions


def check_regions(time: int, data: list[tuple[int, int]], first: int) -> list[str]:
    delay = time - 1
    responses = [response for _, response in data]
    active = (1 << (1 << (2*time+1))) - 1
    groups = response_regions(responses[:first], active)
    lines = []
    names = []
    for start in range(0, len(groups), 4):
        name = f"region{len(names) + 1}"
        names.append(name)
        lines.extend([
            f"private def {name} : List Nat := {lean_list(groups[start:start+4])}",
            "",
            OPTIONS,
            f"private theorem {name}_ok : checkRegions {delay} later {name} = true := by",
            "  decide +kernel",
            "",
        ])
    region_list = " ++ ".join(names)
    region_checks = ",".join(name + "_ok" for name in names)
    lines.extend([
        f"private def regions : List Nat := {region_list}",
        "",
        OPTIONS,
        f"private theorem complete : responseRegions first (allAssignments {delay}) = regions := by",
        "  decide +kernel",
        "",
        f"private theorem responses_ok : checkResponses {delay} (first ++ later) = true := by",
        f"  refine checkResponses_of_regions {delay} first later regions complete ?_",
        f"  simp only [regions,checkRegions_append,{region_checks},Bool.true_and]",
        "",
    ])
    return lines


def minimize_probes(time: int, data: list[tuple[int, int]]) -> list[tuple[int, int]]:
    width = 2 * time + 1
    representatives = {signature(width - 2, word): word for word in range(1 << width)}
    fingerprints = [
        sum((response >> word & 1) << i for i, (_, response) in enumerate(data))
        for word in representatives.values()
    ]
    assert len(set(fingerprints)) == len(representatives)
    kept = []
    for i in reversed(range(len(data))):
        projected = [word & ~(1 << i) for word in fingerprints]
        if len(set(projected)) == len(representatives):
            fingerprints = projected
        else:
            kept.append(data[i])
    return list(reversed(kept))


def generate(time: int, rule: str, samples: int, split: int, audit: bool, minimize: bool) -> str:
    high = RULES[rule]
    observed, classes, data = search(time, high, samples)
    if observed != classes:
        raise ValueError(f"Found only {observed}/{classes} classes at generation {time}")
    if minimize:
        data = minimize_probes(time, data)
    if split >= len(data):
        raise ValueError("The initial partition needs fewer probes than the full certificate")
    flag = str(high).lower()
    delay = time - 1
    namespace = f"CVLab.CausalColumnSeam.Certificate{time}{'HighLife' if high else 'Life'}"
    lines = ["import CVLab.ColumnSeamProbeCertificate", "", f"namespace {namespace}", ""]
    batches = 0
    for start in range(0, len(data), 4):
        batch = data[start:start + 4]
        batches += 1
        lines.extend([
            f"private def patterns{batches} : List Nat :=",
            f"  {lean_list(pattern for pattern, _ in batch)}",
            "",
            f"private def responses{batches} : List Nat :=",
            f"  {lean_list(response for _, response in batch)}",
            "",
            OPTIONS,
            f"private theorem replay{batches} : patterns{batches}.map (sampleLanes {delay} {flag}) = responses{batches} := by",
            "  decide +kernel",
            "",
        ])
    pattern_parts = " ++ ".join(f"patterns{i}" for i in range(1, batches + 1))
    replays = ",".join(f"replay{i}" for i in range(1, batches + 1))
    lines.extend([f"def patterns : List Nat := {pattern_parts}", ""])
    if split:
        before = " ++ ".join(f"responses{i}" for i in range(1, split // 4 + 1))
        after = " ++ ".join(f"responses{i}" for i in range(split // 4 + 1, batches + 1))
        lines.extend([f"private def first : List Nat := {before}", "", f"private def later : List Nat := {after}", ""])
        lines.extend(check_regions(time, data, split))
    else:
        response_parts = " ++ ".join(f"responses{i}" for i in range(1, batches + 1))
        lines.extend([
            f"private def responses : List Nat := {response_parts}",
            "",
            OPTIONS,
            f"private theorem responses_ok : checkResponses {delay} responses = true := by",
            "  decide +kernel",
            "",
        ])
    lines.extend([
        f"theorem checked : checkProbes {delay} {flag} patterns = true := by",
        "  unfold checkProbes patterns",
        f"  simp only [List.map_append,{replays}]",
        f"  simpa only [List.append_assoc,{'first,later' if split else 'responses'}] using responses_ok",
        "",
    ])
    if audit:
        lines.extend([
            "theorem exact_code {height : Nat} (positive : 0 < height) {Code : Type}",
            f"    (encode : Port height {delay} → Code) :",
            f"    ExactCutCode (bankAccepts (probeRule {flag}) {delay}) (bankAccepts (probeRule {flag}) {delay}) encode ↔",
            "      ∀ a b, encode a = encode b → ∀ i, ContiguousSeam.signature a i = ContiguousSeam.signature b i :=",
            f"  code_iff_of_probes {delay} {flag} patterns checked positive encode",
            "",
            "theorem bits_lower (height bits : Nat) (positive : 0 < height)",
            f"    (encode : Port height {delay} → Fin (2^bits))",
            f"    (exact : ExactCutCode (bankAccepts (probeRule {flag}) {delay}) (bankAccepts (probeRule {flag}) {delay}) encode) :",
            f"    height+{2*time} ≤ bits :=",
            f"  bits_lower_of_probes {delay} {flag} patterns checked height bits positive (by omega) encode exact",
            "",
            "#print axioms exact_code",
            "#print axioms bits_lower",
            "",
        ])
    lines.extend([
        f"end {namespace}",
        "",
    ])
    return "\n".join(lines)


def replay_modules(proof: str, time: int, directory: Path, jobs: int) -> None:
    """Kernel-check a generated certificate with separate elaboration processes."""
    namespace = re.search(r"^namespace (\S+)$", proof, re.MULTILINE)[1]
    body = proof[proof.index("private def patterns1"):proof.rindex("end " + namespace)]
    body = re.sub(r"^private (def|theorem) ", r"\1 ", body, flags=re.MULTILINE)
    replay, rest = body.split("\ndef patterns : List", 1)
    scope, rest = rest.split("\ndef region1 :", 1)
    regions, finish = rest.split("\ndef regions :", 1)
    replay_blocks = re.split(r"\n(?=def patterns\d+ :)", replay)
    region_blocks = re.split(r"\n(?=def region\d+ :)", "def region1 :" + regions)
    directory = directory.resolve()
    directory.mkdir(parents=True, exist_ok=True)

    subprocess.run(["lake", "build", "CVLab.ColumnSeamProbeCertificate"], cwd=ROOT, check=True)
    toolchain = subprocess.check_output(["lake", "env", "lean", "--print-prefix"], cwd=ROOT, text=True).strip()
    search = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True).strip()
    paths = [str(directory), *(str((ROOT / path).resolve()) for path in search.split(os.pathsep))]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths))
    lean = str(Path(toolchain) / "bin/lean")

    def check(name: str, imports: list[str], contents: str) -> None:
        header = "".join(f"import {module}\n" for module in imports)
        (directory / f"{name}.lean").write_text(
            f"{header}\nnamespace {namespace}\n\n{contents}\nend {namespace}\n"
        )
        result = subprocess.run(
            [lean, "-o", f"{name}.olean", f"{name}.lean"], cwd=directory, env=env,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        )
        if result.returncode:
            raise RuntimeError(f"{name} exited with status {result.returncode}\n{result.stdout}")
        if result.stdout:
            print(result.stdout, end="", flush=True)
        print(f"Kernel-checked {name}", flush=True)

    def check_blocks(label: str, imports: list[str], blocks: list[str]) -> list[str]:
        names = [f"Seam{time}{label}{i+1:02}" for i in range(len(blocks))]
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            pending = [pool.submit(check, name, imports, block) for name, block in zip(names, blocks)]
            for completed in as_completed(pending):
                completed.result()
        return names

    compiled_replays = check_blocks("Replay", ["CVLab.ColumnSeamProbeCertificate"], replay_blocks)
    scope_name = f"Seam{time}Scope"
    check(scope_name, compiled_replays, "def patterns : List" + scope)
    compiled_regions = check_blocks("Region", [scope_name], region_blocks)
    check(f"Seam{time}Final", compiled_regions, "def regions :" + finish)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("time", type=int, choices=range(3, 7))
    parser.add_argument("rule", choices=RULES)
    parser.add_argument("--samples", type=int, default=5000)
    parser.add_argument("--split", type=int, default=0, choices=range(0, 17, 4),
                        help="number of initial responses defining independent check regions")
    parser.add_argument("--audit", action="store_true", help="include sharp width theorems and their axiom checks")
    parser.add_argument("--minimize", action="store_true", help="remove redundant probes in reverse order")
    parser.add_argument("--directory", type=Path, help="check the generated proof as separate Lean modules in this directory")
    parser.add_argument("--jobs", type=int, default=1, help="parallel module checks with --directory")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.directory and not args.split:
        parser.error("--directory needs a nonzero --split")
    try:
        proof = generate(args.time, args.rule, args.samples, args.split, args.audit, args.minimize)
        if args.directory:
            replay_modules(proof, args.time, args.directory, args.jobs)
        else:
            print(proof, end="")
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
