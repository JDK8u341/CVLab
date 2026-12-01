import CVLab.SeamCountWitness

namespace CVLab.ContiguousSeam.CountTransfer
namespace Difference

abbrev Checks := List (CountSpec × CountSpec)

private abbrev Table := PairTable (Option (List Bool) × Option (List Bool))

private def tableRead (table : Table) (start : Pair) (needFailure : Bool) : Option (List Bool) :=
  let entry := readPair table start
  if needFailure then entry.2 else entry.1

private def tabulate (f : Pair → Bool → Option (List Bool)) : Table :=
  tabulatePairs fun start => (f start false, f start true)

private theorem read_tabulate (f : Pair → Bool → Option (List Bool)) (start : Pair) (need : Bool) :
    tableRead (tabulate f) start need = f start need := by
  cases need <;> simp [tableRead,tabulate]

private def countAt (start : Pair) (next : Bool) : Nat := tripleCount start.1 start.2 next

private def branch (check : CountSpec × CountSpec) (after : Table)
    (start : Pair) (needFailure next : Bool) : Option (List Bool) :=
  let count := countAt start next
  if check.1 count then
    (tableRead after (start.2,next) (needFailure && check.2 count)).map (next :: ·)
  else none

/-- For each overlapping pair, store a suffix accepted by the first sequence
    and a suffix it accepts that violates the second sequence somewhere. -/
private def prepare (finish : Pair) : Checks → Table
  | [] => tabulate fun start needFailure =>
    if !needFailure && (start == finish) then some [] else none
  | check :: rest =>
    let after := prepare finish rest
    tabulate fun start needFailure =>
      (branch check after start needFailure false).orElse
        (fun _ => branch check after start needFailure true)

/-- Reuse the selected suffixes across states and return one distinguishing path. -/
def restore (checks : Checks) (start finish : Pair) : Option (List Bool) :=
  tableRead (prepare finish checks) start true

private def Follows : Checks → Pair → Pair → Bool → List Bool → Prop
  | [], start, finish, needFailure, row => needFailure = false ∧ start = finish ∧ row = []
  | _::_, _, _, _, [] => False
  | check::rest, start, finish, needFailure, next::row =>
    check.1 (countAt start next) = true ∧
      Follows rest (start.2,next) finish (needFailure && check.2 (countAt start next)) row

private theorem follows_exact (checks : Checks) (start finish : Pair) (need : Bool) (row : List Bool) :
    Follows checks start finish need row ↔
      ValidSuffix (checks.map Prod.fst) start row finish ∧
        (need = true → ¬ ValidSuffix (checks.map Prod.snd) start row finish) := by
  induction checks generalizing start need row with
  | nil =>
    cases need <;> simp [Follows,ValidSuffix,and_comm]
  | cons head tail prior =>
    cases row with
    | nil => simp [Follows,ValidSuffix]
    | cons next row =>
      simp only [Follows,prior,List.map_cons,ValidSuffix,countAt]
      cases need <;> cases b : head.2 (tripleCount start.1 start.2 next) <;> simp [b,and_assoc]

private theorem branch_some (check : CountSpec × CountSpec) (checks : Checks) (start finish : Pair)
    (need next : Bool) (row : List Bool)
    (tail_sound : ∀ start need row, tableRead (prepare finish checks) start need = some row →
      Follows checks start finish need row)
    (found : branch check (prepare finish checks) start need next = some row) :
    Follows (check::checks) start finish need row := by
  by_cases allowed : check.1 (countAt start next) = true
  · simp only [branch,allowed,if_true] at found
    obtain ⟨rest,there,rfl⟩ := Option.map_eq_some'.mp found
    exact ⟨allowed,tail_sound _ _ rest there⟩
  · simp [branch,allowed] at found

private theorem table_sound (checks : Checks) (start finish : Pair) (need : Bool) (row : List Bool)
    (found : tableRead (prepare finish checks) start need = some row) :
    Follows checks start finish need row := by
  induction checks generalizing start need row with
  | nil =>
    rw [prepare,read_tabulate] at found
    cases need <;> simp_all [Follows] <;> split at found <;> simp_all
  | cons check checks prior =>
    rw [prepare,read_tabulate] at found
    cases picked : branch check (prepare finish checks) start need false with
    | none =>
      simp only [picked,Option.orElse_none] at found
      exact branch_some _ _ _ _ _ _ _ prior found
    | some actual =>
      rw [picked] at found
      have same : actual = row := Option.some.inj found
      exact branch_some _ _ _ _ _ _ _ prior (same ▸ picked)

private theorem orElse_present (a : Option α) (b : Unit → Option α) :
    (a.orElse b).isSome = (a.isSome || (b ()).isSome) := by
  cases a <;> rfl

private theorem table_complete (checks : Checks) (start finish : Pair) (need : Bool) (row : List Bool)
    (existsPath : Follows checks start finish need row) :
    (tableRead (prepare finish checks) start need).isSome = true := by
  induction checks generalizing start need row with
  | nil =>
    obtain ⟨rfl,rfl,rfl⟩ := existsPath
    rw [prepare,read_tabulate]
    simp
  | cons check checks prior =>
    cases row with
    | nil => exact False.elim existsPath
    | cons next row =>
      obtain ⟨allowed,path⟩ := existsPath
      have hit := prior _ _ _ path
      have real : (branch check (prepare finish checks) start need next).isSome = true := by
        simp only [branch,allowed,if_true,Option.isSome_map',hit]
      rw [prepare,read_tabulate]
      cases next <;> simp [orElse_present,real]

theorem restore_sound (checks : Checks) (start finish : Pair) (row : List Bool)
    (found : restore checks start finish = some row) :
    ValidSuffix (checks.map Prod.fst) start row finish ∧
      ¬ ValidSuffix (checks.map Prod.snd) start row finish := by
  have witness := (follows_exact checks start finish true row).mp (table_sound checks start finish true row found)
  exact ⟨witness.1,witness.2 rfl⟩

theorem restore_complete (checks : Checks) (start finish : Pair) (row : List Bool)
    (legal : ValidSuffix (checks.map Prod.fst) start row finish)
    (illegal : ¬ ValidSuffix (checks.map Prod.snd) start row finish) :
    (restore checks start finish).isSome = true :=
  table_complete checks start finish true row ((follows_exact checks start finish true row).mpr ⟨legal,fun _ => illegal⟩)

/-- Compute the shared table once before inspecting the four initial pairs. -/
def restoreAny (checks : Checks) (finish : Pair) : Option (Pair × List Bool) :=
  let prepared := prepare finish checks
  seedOptions.findSome? fun start => (tableRead prepared start true).map (start,·)

theorem restoreAny_sound (checks : Checks) (finish start : Pair) (row : List Bool)
    (found : restoreAny checks finish = some (start,row)) :
    ValidSuffix (checks.map Prod.fst) start row finish ∧
      ¬ ValidSuffix (checks.map Prod.snd) start row finish := by
  unfold restoreAny at found
  dsimp only at found
  obtain ⟨pair,_,selected⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨bits,pick,equal⟩ := Option.map_eq_some'.mp selected
  cases equal
  exact restore_sound checks start finish row pick

theorem restoreAny_complete (checks : Checks) (finish start : Pair) (row : List Bool)
    (legal : ValidSuffix (checks.map Prod.fst) start row finish)
    (illegal : ¬ ValidSuffix (checks.map Prod.snd) start row finish) :
    (restoreAny checks finish).isSome = true := by
  simp only [restoreAny,List.findSome?_isSome_iff,Option.isSome_map']
  have listed : start ∈ seedOptions := by
    rcases start with ⟨a,b⟩
    cases a <;> cases b <;> decide
  exact ⟨start,listed,restore_complete checks start finish row legal illegal⟩

end Difference
end CVLab.ContiguousSeam.CountTransfer
