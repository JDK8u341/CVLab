import CVLab.ContiguousSeamCode
import CVLab.FiniteBoard

namespace CVLab.ContiguousSeam.CountTransfer

/-- Consecutive adjacent triples overlap in two bits. Each segment
    exposes one pair on either end as a typed boundary. -/
abbrev Pair := Bool × Bool

abbrev CountSpec := Nat → Bool

abbrev Transfer := Vector (Vector Bool 4) 4

private def states : Vector Pair 4 := #v[(false,false),(true,false),(false,true),(true,true)]

private def idOf (p : Pair) : Fin 4 :=
  ⟨bit p.1+2*bit p.2,by
    rcases p with ⟨a,b⟩
    cases a <;> cases b <;> decide⟩

private theorem state_roundtrip (p : Pair) : states.get (idOf p) = p := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

private theorem id_roundtrip (i : Fin 4) : idOf (states.get i) = i :=
  (by decide +kernel : ∀ j : Fin 4, idOf (states.get j) = j) i

private theorem get_ofFn (f : Fin n → α) (i : Fin n) : (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = _
  simp only [Vector.getElem_ofFn]

def tabulate (f : Pair → Pair → Bool) : Transfer :=
  .ofFn fun l => .ofFn fun r => f (states.get l) (states.get r)

def read (table : Transfer) (l r : Pair) : Bool := (table.get (idOf l)).get (idOf r)

@[simp] theorem read_tabulate (f : Pair → Pair → Bool) (l r : Pair) :
    read (tabulate f) l r = f l r := by simp only [read,tabulate,get_ofFn,state_roundtrip]

private theorem transfer_ext (a b : Transfer) (same : ∀ l r, read a l r = read b l r) : a = b := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  simpa only [read,id_roundtrip] using same (states.get ⟨i,hi⟩) (states.get ⟨j,hj⟩)

def searchPair (f : Pair → Bool) : Bool := (List.finRange 4).any fun i => f (states.get i)

theorem searchPair_exact (f : Pair → Bool) :
    searchPair f = true ↔ ∃ p, f p = true := by
  simp only [searchPair,List.any_eq_true]
  constructor
  · rintro ⟨i,_,accepts⟩
    exact ⟨states.get i,accepts⟩
  · rintro ⟨p,accepts⟩
    exact ⟨idOf p,mem_finRange _,by simpa only [state_roundtrip] using accepts⟩

abbrev PairTable (α : Type) := Vector α 4

def tabulatePairs (f : Pair → α) : PairTable α := .ofFn fun i => f (states.get i)

def readPair (m : PairTable α) (p : Pair) : α := m.get (idOf p)

@[simp] theorem read_tabulate_pairs (f : Pair → α) (p : Pair) : readPair (tabulatePairs f) p = f p := by
  simp only [readPair,tabulatePairs,get_ofFn,state_roundtrip]

abbrev Message := PairTable Bool

def tabulateMessage (f : Pair → Bool) : Message := tabulatePairs f

def readMessage (m : Message) (p : Pair) : Bool := readPair m p

@[simp] theorem read_tabulate_message (f : Pair → Bool) (p : Pair) :
    readMessage (tabulateMessage f) p = f p := by
  exact read_tabulate_pairs f p

theorem message_ext (a b : Message) (same : ∀ p, readMessage a p = readMessage b p) : a = b := by
  apply Vector.ext
  intro i fits
  simpa only [readMessage,readPair,id_roundtrip] using same (states.get ⟨i,fits⟩)

def identity : Transfer := tabulate (fun l r => decide (l = r))

def join (a b : Transfer) : Transfer :=
  tabulate fun l r => searchPair fun middle => read a l middle && read b middle r

theorem read_join (a b : Transfer) (l r : Pair) :
    read (join a b) l r = true ↔ ∃ middle, read a l middle = true ∧ read b middle r = true := by
  simp only [join,read_tabulate,searchPair_exact,Bool.and_eq_true_iff]

theorem join_identity (a : Transfer) : join identity a = a := by
  apply transfer_ext
  intro l r
  apply Bool.eq_iff_iff.mpr
  simp only [read_join,identity,read_tabulate,decide_eq_true_eq]
  constructor
  · rintro ⟨_,rfl,h⟩
    exact h
  · exact fun h => ⟨l,rfl,h⟩

theorem identity_right (a : Transfer) : join a identity = a := by
  apply transfer_ext
  intro l r
  apply Bool.eq_iff_iff.mpr
  simp only [read_join,identity,read_tabulate,decide_eq_true_eq]
  constructor
  · rintro ⟨_,h,rfl⟩
    exact h
  · exact fun h => ⟨r,h,rfl⟩

theorem join_assoc (a b c : Transfer) : join (join a b) c = join a (join b c) := by
  apply transfer_ext
  intro l r
  apply Bool.eq_iff_iff.mpr
  simp only [read_join]
  constructor
  · rintro ⟨y,⟨x,h₁,h₂⟩,h₃⟩
    exact ⟨x,h₁,y,h₂,h₃⟩
  · rintro ⟨x,h₁,y,h₂,h₃⟩
    exact ⟨y,⟨x,h₁,h₂⟩,h₃⟩

def one (allowed : CountSpec) : Transfer :=
  tabulate fun l r => (l.2 == r.1) && allowed (tripleCount l.1 l.2 r.2)

def scan : List CountSpec → Transfer
  | [] => identity
  | allowed::tail => join (one allowed) (scan tail)

theorem scan_append (left right : List CountSpec) :
    scan (left++right) = join (scan left) (scan right) := by
  induction left with
  | nil => exact (join_identity _).symm
  | cons allowed tail ih =>
    simp only [List.cons_append,scan,ih,join_assoc]

def edgeBits (input : Nat → Bool) (i : Nat) : Pair := (input i,input (i+1))

def fits : List CountSpec → (Nat → Bool) → Prop
  | [], _ => True
  | accepted::tail, input => accepted (tripleCount (input 0) (input 1) (input 2)) = true ∧
    fits tail (fun i => input (i+1))

private def prepend (first : Bool) (tail : Nat → Bool) : Nat → Bool
  | 0 => first
  | i+1 => tail i

theorem scan_reads (checks : List CountSpec) (left right : Pair) :
    read (scan checks) left right = true ↔ ∃ input : Nat → Bool,
      edgeBits input 0 = left ∧ edgeBits input checks.length = right ∧ fits checks input := by
  induction checks generalizing left right with
  | nil =>
    simp only [scan,identity,read_tabulate,decide_eq_true_eq,List.length_nil,fits,and_true]
    constructor
    · rintro rfl
      exact ⟨prepend left.1 (fun _ => left.2),by cases left; rfl,by cases left; rfl⟩
    · rintro ⟨_,h₁,h₂⟩
      exact h₁.symm.trans h₂
  | cons check tail ih =>
    simp only [scan,read_join,one,read_tabulate,Bool.and_eq_true_iff,beq_iff_eq,ih,List.length_cons,fits]
    constructor
    · rintro ⟨middle,⟨overlap,allowed⟩,input,start,finish,remaining⟩
      have at₀ : input 0 = middle.1 := congrArg Prod.fst start
      have at₁ : input 1 = middle.2 := congrArg Prod.snd start
      refine ⟨prepend left.1 input,?_,finish,?_,remaining⟩
      · exact Prod.ext rfl (at₀.trans overlap.symm)
      · change check (tripleCount left.1 (input 0) (input 1)) = true
        rw [at₀,at₁,← overlap]
        exact allowed
    · rintro ⟨input,start,finish,allowed,remaining⟩
      let middle := edgeBits input 1
      have at₀ : input 0 = left.1 := congrArg Prod.fst start
      have at₁ : input 1 = left.2 := congrArg Prod.snd start
      refine ⟨middle,⟨at₁.symm,?_⟩,fun i => input (i+1),rfl,finish,remaining⟩
      change check (tripleCount left.1 left.2 (input 2)) = true
      rwa [at₀,at₁] at allowed

theorem fits_congr (checks : List CountSpec) (a b : Nat → Bool)
    (same : ∀ i < checks.length+2, a i = b i) : fits checks a ↔ fits checks b := by
  induction checks generalizing a b with
  | nil => rfl
  | cons check tail ih =>
    simp only [fits,same 0 (by simp),same 1 (by simp),same 2 (by simp)]
    rw [ih (fun i => a (i+1)) (fun i => b (i+1)) (fun i bound => same (i+1) (by simp at *; omega))]

/-- Exact realizability over a finite Boolean column with typed endpoint pairs. -/
theorem scan_port (checks : List CountSpec) (left right : Pair) :
    read (scan checks) left right = true ↔ ∃ p : Port checks.length,
      edgeBits p.getLsbD 0 = left ∧ edgeBits p.getLsbD checks.length = right ∧ fits checks p.getLsbD := by
  rw [scan_reads]
  constructor
  · rintro ⟨input,start,finish,yes⟩
    let p := BitVec.ofNat (checks.length+2) (packBits input 0 (checks.length+2))
    have packed (i : Nat) (valid : i < checks.length+2) : p.getLsbD i = input i := by
      simp only [p,BitVec.getLsbD_ofNat,decide_eq_true valid,Bool.true_and,testBit_packBits,
        Nat.zero_add,Nat.zero_le,true_and,if_pos valid]
    refine ⟨p,?_,?_,(fits_congr checks p.getLsbD input packed).mpr yes⟩
    · simpa only [edgeBits,packed 0 (by omega),packed 1 (by omega)] using start
    · simpa only [edgeBits,packed _ (by omega : checks.length < checks.length+2),
        packed _ (by omega : checks.length+1 < checks.length+2)] using finish
  · rintro ⟨p,start,finish,yes⟩
    exact ⟨p.getLsbD,start,finish,yes⟩

theorem fits_iff_rows (checks : List CountSpec) (input : Nat → Bool) :
    fits checks input ↔
      ∀ j : Fin checks.length, checks[j] (tripleCount (input j.val) (input (j.val+1)) (input (j.val+2))) = true := by
  induction checks generalizing input with
  | nil =>
    constructor
    · intro _ j
      exact Fin.elim0 j
    · intro _
      trivial
  | cons spec rest ih =>
    simp only [fits,ih]
    constructor
    · rintro ⟨first,tail⟩ ⟨j,bound⟩
      cases j with
      | zero => exact first
      | succ i =>
        have within : i < rest.length := by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using bound
        exact tail ⟨i,within⟩
    · intro all
      refine ⟨all ⟨0,by simp⟩,fun ⟨j,bound⟩ => ?_⟩
      exact all ⟨j+1,by simp only [List.length_cons,Nat.succ_lt_succ_iff]; exact bound⟩

theorem scan_signatures (checks : List CountSpec) (left right : Pair) :
    read (scan checks) left right = true ↔ ∃ p : Port checks.length,
      edgeBits p.getLsbD 0 = left ∧ edgeBits p.getLsbD checks.length = right ∧
        ∀ j : Fin checks.length, checks[j] (signature p j) = true := by
  simp only [scan_port,fits_iff_rows,signature]

def feasible (checks : List CountSpec) (initial final : Pair → Bool) : Bool :=
  let table := scan checks
  searchPair fun l => initial l && searchPair fun r => final r && read table l r

theorem feasible_iff (checks : List CountSpec) (initial final : Pair → Bool) :
    feasible checks initial final = true ↔ ∃ p : Port checks.length,
      initial (edgeBits p.getLsbD 0) = true ∧ final (edgeBits p.getLsbD checks.length) = true ∧
        ∀ j : Fin checks.length, checks[j] (signature p j) = true := by
  simp only [feasible,searchPair_exact,Bool.and_eq_true_iff,scan_signatures]
  constructor
  · rintro ⟨l,inL,r,inR,p,rfl,rfl,fits⟩
    exact ⟨p,inL,inR,fits⟩
  · rintro ⟨p,inL,inR,fits⟩
    exact ⟨_,inL,_,inR,p,rfl,rfl,fits⟩

private theorem feasible_pinned (checks : List CountSpec) (left right : Pair) :
    feasible checks (fun p => decide (p = left)) (fun p => decide (p = right)) =
      read (scan checks) left right := by
  apply Bool.eq_iff_iff.mpr
  simp only [feasible,searchPair_exact,Bool.and_eq_true_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨_,rfl,_,rfl,read⟩
    exact read
  · intro read
    exact ⟨left,rfl,right,rfl,read⟩

/-- Two segments are substitutable in every adjoining sequence and
    under every endpoint request exactly when their tables agree. -/
theorem substitution_iff (segment replacement : List CountSpec) :
    scan segment = scan replacement ↔
      ∀ before after initial final,
        feasible (before ++ segment ++ after) initial final =
        feasible (before ++ replacement ++ after) initial final := by
  constructor
  · intro same before after initial final
    simp only [feasible,scan_append,same]
  · intro same
    apply transfer_ext
    intro left right
    simpa only [List.nil_append,List.append_nil,feasible_pinned] using
      same [] [] (fun p => decide (p = left)) (fun p => decide (p = right))

end CVLab.ContiguousSeam.CountTransfer
