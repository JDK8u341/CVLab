"""Replay the two final HighLife ninth-line certificates in Lean's kernel."""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
MODULE = "HighLifeNinthParts"
BITS = 9
STANDARD_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}


@dataclass(frozen=True)
class Slab:
    depth: int
    rows: int
    columns: int

    @property
    def centered(self) -> bool:
        return self.depth == 8

    def first_column(self, row: int) -> int:
        return row if self.centered else 0

    def name(self, row: int, column: int) -> str:
        return f"Cut{self.depth}_{row}_{column}"

    def claim(self, row: int, column: int) -> str:
        if self.centered:
            return f"gapSlabOrientedBlock true (ninthCutSlab true 8) true {BITS} {BITS} {row} {column} = 0"
        return f"gapSlabBlock true ninthHighNeighborSlab {BITS} {BITS} {row} {column} = 0"

    def parts(self) -> list[tuple[int, int]]:
        return [(row, column) for row in range(self.rows)
                for column in range(self.first_column(row), self.columns)]


PLANS = (Slab(7, 2, 5), Slab(8, 5, 5))
EARLIER_CERTIFICATES = tuple(
    f"CVLab.Certificates.Ninth{where}{rule}"
    for rule in ("Life", "HighLife") for where in ("Outer", "Inner")
)
RESULTS = (
    "ninthHighLife_column_blank", "ninthHighLife_uniform_cutoff_iff",
    "ninthHighLife_piece_read", "ninthHighLife_run_read",
    "ninthHighLife_isolated_read", "ninthHighLife_indexed_read",
)


def block_source(plan: Slab, row: int, column: int) -> str:
    dependency = "PeriodicNinthSchedule" if plan.centered else "PeriodicNinthHighCut"
    return f"""import CVLab.{dependency}

namespace CVLab.PeriodicColumns

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem {plan.name(row, column)} :
    {plan.claim(row, column)} := by decide +kernel

end CVLab.PeriodicColumns
"""


def alternatives(variable: str, choices: range, indent: str) -> list[str]:
    equalities = " ∨ ".join(f"{variable} = {choice}" for choice in choices)
    branches = " | ".join("rfl" for _ in choices)
    return [
        f"{indent}have cases{variable} : {equalities} := by omega",
        f"{indent}rcases cases{variable} with {branches}",
    ]


def dispatch(plan: Slab) -> str:
    if plan.centered:
        lines = [
            f"private theorem centeredChecked : ∀ a < {plan.rows}, ∀ b < {plan.columns}, a ≤ b →",
            f"    gapSlabOrientedBlock true (ninthCutSlab true 8) true {BITS} {BITS} a b = 0 := by",
            "  intro a left b right ordered",
        ]
    else:
        lines = [
            f"private theorem neighborChecked : ninthHighNeighborCheck {BITS} {BITS} {plan.rows} {plan.columns} := by",
            "  refine ⟨by decide, by decide, ?_⟩",
            "  intro a left b right",
        ]
    lines.extend(alternatives("a", range(plan.rows), "  "))
    for row in range(plan.rows):
        choices = range(plan.first_column(row), plan.columns)
        case, split = alternatives("b", choices, "")
        lines.extend([f"  · {case}", f"    {split}"])
        lines.extend(f"    · exact {plan.name(row, column)}" for column in choices)
    return "\n".join(lines)


def assembly() -> str:
    imports = ["import CVLab.PeriodicNinthHighCut", "import CVLab.PeriodicNinthIndexed"]
    imports.extend(f"import {MODULE}.{plan.name(a, b)}"
                   for plan in PLANS for a, b in plan.parts())
    return "\n".join(imports) + """

namespace CVLab.PeriodicColumns

""" + "\n\n".join(dispatch(plan) for plan in PLANS) + f"""

theorem {RESULTS[0]} (row : Int → Bool) (origin z : Int) (hole : row z = false)
    (t : Nat) (late : 17 ≤ t) (d : Nat) (inside : d ≤ 8) :
    evolve highLife t (rowSeed origin row) (z,origin-t+d) = false :=
  ninthHigh_column_of_neighbor_and_ordered_last_check
    ⟨{BITS},{BITS},{PLANS[0].rows},{PLANS[0].columns},neighborChecked⟩
    {BITS} {PLANS[1].rows} (by decide) centeredChecked row origin z hole t late d inside

theorem {RESULTS[1]} (clock : Nat) :
    (∀ (seed : Int → Bool) (age : Nat) (x : Int), clock ≤ age → seed x = false →
      evolve highLife age (rowSeed 0 seed) (x,8-(age : Int)) = false) ↔ 17 ≤ clock := by
  constructor
  · exact ninth_highlife_uniform_cutoff_lower clock
  · intro enough seed age x late hole
    have dark := {RESULTS[0]} seed 0 x hole age (Nat.le_trans enough late) 8 (by decide)
    have same : (0-(age : Int)+(8 : Nat) : Int) = 8-(age : Int) := by omega
    rw [same] at dark
    exact dark

theorem {RESULTS[2]} (row : Int → Bool) (origin a : Int) (width elapsed : Nat)
    (piece : NinthPiece true width) (accepted : compileNinthPiece true row a width = some piece)
    (j : Fin width) (i : Fin 9) :
    ((piece.advance elapsed).columns[j.val]'(j.isLt))[i.val]'(i.isLt) =
      evolve highLife (17+elapsed) (rowSeed origin row)
        (a+j.val,origin-((17+elapsed : Nat) : Int)+i.val) := by
  have settled : NinthGuardsSettle true := by
    unfold NinthGuardsSettle
    exact {RESULTS[0]}
  exact NinthPiece.read_planar true settled row origin a width elapsed piece accepted j i

theorem {RESULTS[3]} (row : Int → Bool) (origin a : Int) (width t : Nat)
    (live : ∀ y, a ≤ y → y < a+width → row y = true)
    (left : row (a-1) = false) (right : row (a+width) = false)
    (x : Int) (lo : a ≤ x) (hi : x < a+width) :
    readNinthRun true row width t x = evolve highLife t (rowSeed origin row) (x,origin-t+8) := by
  have settled : NinthGuardsSettle true := by
    unfold NinthGuardsSettle
    exact {RESULTS[0]}
  exact readNinthRun_exact true settled row origin a width t live left right x lo hi

theorem {RESULTS[4]} (origin lo hi : Int) (t : Nat) (x : Int) (order : lo ≤ hi) :
    readNinthIsolated true lo hi t x = evolve highLife t (rowSeed origin (liveInterval lo hi)) (x,origin-t+8) := by
  have settled : NinthGuardsSettle true := by
    unfold NinthGuardsSettle
    exact {RESULTS[0]}
  exact readNinthIsolated_planar true settled origin lo hi t x order

theorem {RESULTS[5]} (program : FrontProgram p) (x : Int) :
    program.ninth true x =
      evolve highLife program.time program.initial (x,program.origin-program.time+8) ∧
    program.ninth true x =
      evolve highLife program.time program.initial (x,program.origin+program.time-8) := by
  have settled : NinthGuardsSettle true := by
    unfold NinthGuardsSettle
    exact {RESULTS[0]}
  exact ⟨program.ninth_exact true settled x,program.ninth_above true settled x⟩

#print axioms {RESULTS[0]}
#print axioms {RESULTS[1]}
#print axioms {RESULTS[2]}
#print axioms {RESULTS[3]}
#print axioms {RESULTS[4]}
#print axioms {RESULTS[5]}

end CVLab.PeriodicColumns
"""


def lake_output(*args: str) -> str:
    return subprocess.check_output(["lake", *args], cwd=ROOT, text=True).strip()


def build(directory: Path, jobs: int) -> None:
    for target in (*EARLIER_CERTIFICATES, "CVLab.PeriodicNinthHighCut", "CVLab.PeriodicNinthIndexed"):
        subprocess.run(["lake", "build", target], cwd=ROOT, check=True)

    lib = ROOT / ".lake/build/lib/lean/CVLab"
    prefix = lake_output("env", "lean", "--print-prefix")
    lean = Path(prefix) / "bin/lean"
    paths = lake_output("env", "printenv", "LEAN_PATH").split(os.pathsep)
    search = [str(directory), *(str((ROOT / path).resolve()) for path in paths)]
    environment = dict(os.environ, LEAN_PATH=os.pathsep.join(search))

    def check_lean(*args: str) -> str:
        result = subprocess.run(
            [str(lean), *args], cwd=directory, env=environment, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        if result.returncode:
            raise RuntimeError(f"Lean exited with {result.returncode}: {args[-1]}\n{result.stdout}")
        return result.stdout

    parts_dir = directory / MODULE
    parts_dir.mkdir(parents=True, exist_ok=True)

    def replay(plan: Slab, row: int, col: int) -> str:
        name = plan.name(row, col)
        source = parts_dir / f"{name}.lean"
        compiled = parts_dir / f"{name}.olean"
        expected = block_source(plan, row, col)
        dependency = lib / ("PeriodicNinthSchedule.olean" if plan.centered else "PeriodicNinthHighCut.olean")
        if (
            compiled.exists() and source.exists() and source.read_text() == expected
            and compiled.stat().st_mtime_ns >= max(source.stat().st_mtime_ns, dependency.stat().st_mtime_ns)
        ):
            return name
        source.write_text(expected)
        with TemporaryDirectory(prefix=f".{name}-", dir=parts_dir) as pending:
            artifact = Path(pending) / compiled.name
            check_lean("-o", str(artifact), f"{MODULE}/{source.name}")
            artifact.replace(compiled)
        return name

    blocks = [(plan, a, b) for plan in PLANS for a, b in plan.parts()]
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        pending = [pool.submit(replay, *block) for block in blocks]
        try:
            for count, task in enumerate(as_completed(pending), start=1):
                print(f"{count}/{len(blocks)} kernel-checked: {task.result()}", flush=True)
        except BaseException:
            for task in pending:
                task.cancel()
            raise

    path = directory / "HighLifeNinthExact.lean"
    path.write_text(assembly())
    audit = check_lean("-o", "HighLifeNinthExact.olean", path.name)
    print(audit, end="")
    for name in RESULTS:
        full_name = f"CVLab.PeriodicColumns.{name}"
        if f"'{full_name}' does not depend on any axioms" in audit:
            continue
        match = re.search(rf"'{re.escape(full_name)}' depends on axioms: \[([^\]]*)\]", audit)
        if not match or set(re.split(r"\s*,\s*", match[1])) - STANDARD_AXIOMS:
            raise RuntimeError(f"Unexpected axiom audit for {name}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--directory", type=Path, required=True, help="keep Lean sources and compiled blocks")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    build(args.directory.resolve(), args.jobs)


if __name__ == "__main__":
    main()
