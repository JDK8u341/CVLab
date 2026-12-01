"""Build the optional split Lean kernel certificate for HighLife generation 18."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
IMPORTS = """import CVLab.HighLifeBatchedParity
open CVLab.UniformRows CVLab.UniformRows.PackedParity
"""
PART = IMPORTS + """set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem highLife18Part{index} :
    batchParity 7 9 (((clearWords 7).drop {offset}).take 2) = {bit} := by
  decide +kernel
"""
PART_COUNT = 321
STANDARD_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}


def lake_output(*args: str) -> str:
    return subprocess.check_output(["lake", *args], cwd=ROOT, text=True).strip()


def assembly(bits: list[str]) -> str:
    lines = ["import CVLab.HighLife18Bridge"]
    lines.extend(f"import HighLife18Parts.Part{i:03}" for i in range(PART_COUNT))
    lines.extend([
        "",
        "open CVLab.UniformRows CVLab.UniformRows.PackedParity",
        "",
        "private theorem tail321 : batchParity 7 9 ((clearWords 7).drop 642) = false := by",
        "  decide +kernel",
        "",
    ])
    parity = False
    for i in reversed(range(PART_COUNT)):
        parity ^= bits[i] == "true"
        truth = str(parity).lower()
        lines.extend([
            f"private theorem tail{i} : batchParity 7 9 ((clearWords 7).drop {2*i}) = {truth} := by",
            f"  rw [batchParity_split 7 9 2 ((clearWords 7).drop {2*i}),highLife18Part{i},List.drop_drop]",
            f"  change Bool.xor {bits[i]} (batchParity 7 9 ((clearWords 7).drop {2*i+2})) = {truth}",
            f"  rw [tail{i+1}]",
            "  rfl",
            "",
        ])
    lines.extend([
        "theorem highLife18BatchesZero : crossBatches 7 9 = false := tail0",
        "",
        "theorem highLife18ExactDegree : CVLab.BooleanInteraction.ExactDegree 34 (windowReadout true 18) :=",
        "  generation18_degree_of_batches highLife18BatchesZero",
        "",
        "#print axioms highLife18BatchesZero",
        "#print axioms highLife18ExactDegree",
        "",
    ])
    return "\n".join(lines)


def build(directory: Path, jobs: int) -> None:
    subprocess.run(["lake", "build", "CVLab.HighLife18Bridge"], cwd=ROOT, check=True)
    lean = Path(lake_output("env", "lean", "--print-prefix")) / "bin/lean"
    entries = lake_output("env", "printenv", "LEAN_PATH").split(os.pathsep)
    search = [str(directory), *(str((ROOT / entry).resolve()) for entry in entries)]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(search))
    dependency = ROOT / ".lake/build/lib/lean/CVLab/HighLifeBatchedParity.olean"

    def run(*args: str) -> str:
        checked = subprocess.run(
            [str(lean), *args], cwd=directory, env=env, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        if checked.returncode:
            raise RuntimeError(checked.stdout)
        return checked.stdout

    (directory / "HighLife18Parts").mkdir(parents=True, exist_ok=True)
    (directory / "Calc.lean").write_text(
        IMPORTS + "#eval (List.range 321).map (fun i => batchParity 7 9 (((clearWords 7).drop (2*i)).take 2))\n"
    )
    bits = re.findall(r"\b(true|false)\b", run("Calc.lean"))
    if len(bits) != PART_COUNT:
        raise RuntimeError(f"Expected {PART_COUNT} batch results, received {len(bits)}")

    def check(i: int) -> None:
        module = f"HighLife18Parts/Part{i:03}"
        source = directory / f"{module}.lean"
        compiled = directory / f"{module}.olean"
        expected = PART.format(index=i, offset=2*i, bit=bits[i])
        if (
            compiled.exists()
            and source.exists()
            and source.read_text() == expected
            and compiled.stat().st_mtime_ns >= max(source.stat().st_mtime_ns, dependency.stat().st_mtime_ns)
        ):
            return
        source.write_text(expected)
        pending = directory / f"{module}.olean.pending"
        run("-o", str(pending), f"{module}.lean")
        pending.replace(compiled)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for done, _ in enumerate(pool.map(check, range(PART_COUNT)), start=1):
            if done % 24 == 0 or done == PART_COUNT:
                print(f"Kernel-checked {done}/{PART_COUNT} parts", flush=True)

    (directory / "HighLife18Exact.lean").write_text(assembly(bits))
    audit = run("-o", "HighLife18Exact.olean", "HighLife18Exact.lean")
    print(audit, end="")
    for name in ("highLife18BatchesZero", "highLife18ExactDegree"):
        if f"'{name}' does not depend on any axioms" in audit:
            continue
        match = re.search(rf"'{name}' depends on axioms: \[([^\]]*)\]", audit)
        if not match or set(re.split(r"\s*,\s*", match[1])) - STANDARD_AXIOMS:
            raise RuntimeError(f"Unexpected axiom audit for {name}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--directory", type=Path, help="keep the generated Lean sources and reuse compiled parts")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.directory is None:
        with TemporaryDirectory(prefix="cvlab-highlife18-") as directory:
            build(Path(directory), args.jobs)
    else:
        build(args.directory.resolve(), args.jobs)


if __name__ == "__main__":
    main()
