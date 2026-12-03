import CVLab.DelayedBlockObservationCore
import CVLab.DelayedBlockTreePrograms
import CVLab.NamedSeparatorGlue

namespace CVLab.DelayedBlocks.Dense.Named.HistoryResidual

open IndependentEncoding
abbrev EmptyGraph (n : Nat) : Problem n := embed ([] : List (Fin n × Fin n))
abbrev Partial (n : Nat) := Fin n → Fin 3

def fixed (s : Fin 3) : Option Bool :=
  if s.val = 0 then none else some (s.val = 2)

def allows (s : Fin 3) (b : Bool) : Bool := (fixed s).all (· == b)

def graphProbe (graph : List (Fin n × Fin n)) (i : Fin n) (b : Bool) : Observation :=
  ⟨2,outputSite true (address graph i),b⟩

def graphHistoryOf (graph : List (Fin n × Fin n)) (p : Partial n) : List Observation :=
  (List.finRange n).filterMap fun i => (fixed (p i)).map (graphProbe graph i)

theorem graphProbe_exact {graph : List (Fin n × Fin n)} (program : Program (embed graph) true) (i : Fin n) (b : Bool) :
    evolve (rule true) (graphProbe graph i b).time program.decode (graphProbe graph i b).site = (graphProbe graph i b).value ↔ selectedOf program i = b := by
  change evolve _ 2 _ (outputSite true (address graph i)) = b ↔ _
  rw [program_read]

theorem graphHistoryOf_exact {graph : List (Fin n × Fin n)} (program : Program (embed graph) true) (p : Partial n) :
    program.Matches (graphHistoryOf graph p) ↔ ∀ i, allows (p i) (selectedOf program i) = true := by
  constructor
  · intro matchAll i
    cases h : fixed (p i) with
    | none => simp [allows,h]
    | some b =>
      have listed : graphProbe graph i b ∈ graphHistoryOf graph p :=
        List.mem_filterMap.mpr ⟨i,mem_finRange i,by simp [h]⟩
      have equal := (graphProbe_exact program i b).mp (matchAll _ listed)
      simp [allows,h,equal]
  · intro all obs listed
    obtain ⟨i,_,hit⟩ := List.mem_filterMap.mp listed
    cases h : fixed (p i) with
    | none => simp [h] at hit
    | some b =>
      have eq : graphProbe graph i b = obs := by simpa [h] using hit
      subst obs
      apply (graphProbe_exact program i b).mpr
      have := all i
      exact (show b = selectedOf program i by simpa [allows,h] using this).symm

abbrev probe {n : Nat} := @graphProbe n []
abbrev historyOf {n : Nat} := @graphHistoryOf n []

def Feasible (n : Nat) (xs : List Observation) := ∃ w : Program (EmptyGraph n) true, w.Matches xs

theorem append_probe (p : Partial n) (i : Fin n) (b : Bool) :
    Feasible n (historyOf p ++ [probe i b]) ↔ allows (p i) b = true := by
  constructor
  · rintro ⟨w,h⟩
    have good : w.Matches (historyOf p) := fun x seen => h x (List.mem_append_left _ seen)
    have pick := (graphProbe_exact w i b).mp (h _ (List.mem_append_right _ (by simp)))
    rw [← pick]
    exact (graphHistoryOf_exact w p).mp good i
  · intro yes
    let bits (j : Fin n) := if j = i then b else (fixed (p j)).getD false
    have valid : Independent [] bits := by simp [Independent]
    let w := chosenProgram [] bits valid
    have pick : selectedOf w = bits := selected_chosen [] bits valid
    have good : w.Matches (historyOf p) := (graphHistoryOf_exact w p).mpr (fun j => by
      rw [pick]
      by_cases eq : j = i
      · subst j; simpa [bits] using yes
      · cases h : fixed (p j) <;> simp [bits,eq,allows,h])
    refine ⟨w,fun x member => ?_⟩
    rcases List.mem_append.mp member with h|h
    · exact good x h
    · have eq : x = probe i b := List.mem_singleton.mp h
      subst x
      exact (graphProbe_exact w i b).mpr (by rw [pick]; simp [bits])

theorem fixed_distinct (a b : Fin 3) (h : ∀ v, allows a v = allows b v) : a = b := by
  have u := h false
  have v := h true
  clear h
  revert u v
  decide +revert

private def firstBit (s : Fin 3) := (fixed s).getD false

private theorem allows_first (s : Fin 3) : allows s (firstBit s) = true := by decide +revert

private def impossible (i : Fin n) := [probe i false,probe i true]

private theorem impossible_suffix (i : Fin n) (xs : List Observation) :
    ¬ Feasible n (impossible i ++ xs) := by
  rintro ⟨w,h⟩
  have lo := (graphProbe_exact w i false).mp (h _ (by simp [impossible]))
  have hi := (graphProbe_exact w i true).mp (h _ (by simp [impossible]))
  simp [lo] at hi

private def representative (n : Nat) (i : Fin n) : Fin (3^n + 1) → List Observation :=
  Fin.lastCases (impossible i) (fun k => historyOf ((NamedSeparatorGlue.boundaryCode 3 n).unrank k))

/-- Even deciding feasibility after a *single* second-generation probe forces this many distinct histories. -/
theorem probe_lower (i₀ : Fin n) (encode : List Observation → Fin labels) (answer : Fin labels → Fin n → Bool → Bool)
    (exactRead : ∀ history i b, answer (encode history) i b = true ↔ Feasible n (history ++ [probe i b])) :
    3^n + 1 ≤ labels := by
  let code := NamedSeparatorGlue.boundaryCode 3 n
  let image : Fin (3^n+1) → Fin n → Bool → Bool := Fin.lastCases (fun _ _ => false)
    (fun k i b => allows (code.unrank k i) b)
  have distinct (u v : Fin (3^n+1)) (h : image u = image v) : u = v := by
    cases u using Fin.lastCases with
    | last =>
      cases v using Fin.lastCases with
      | last => rfl
      | cast v =>
        have bad := congrFun (congrFun h i₀) (firstBit (code.unrank v i₀))
        simp [image,allows_first] at bad
    | cast u =>
      cases v using Fin.lastCases with
      | last =>
        have bad := congrFun (congrFun h i₀) (firstBit (code.unrank u i₀))
        simp [image,allows_first] at bad
      | cast v =>
        have equal : code.unrank u = code.unrank v := funext fun i => fixed_distinct _ _
          (fun b => by simpa only [image,Fin.lastCases_castSucc] using congrFun (congrFun h i) b)
        have : u = v := by simpa only [code.right_inv] using congrArg code.rank equal
        rw [this]
  apply (TreeEncoding.image_capacity (NamedTreeCounts.Code.identity _) image (fun _ _ => false) distinct labels).mp
  refine ⟨fun k => encode (representative n i₀ k),answer,fun k => ?_⟩
  funext i b
  cases k using Fin.lastCases with
  | last =>
    simp only [representative,image,Fin.lastCases_last]
    exact Bool.eq_false_iff.mpr (fun yes => impossible_suffix i₀ _ ((exactRead _ i b).mp yes))
  | cast k =>
    simp only [representative,image,Fin.lastCases_castSucc]
    exact Bool.eq_iff_iff.mpr ((exactRead _ i b).trans (append_probe _ i b))

private def live (m : Mask) := m.blank || m.both
private def tag (m : Mask) : Fin 3 := if m.blank then (if m.both then 0 else 1) else 2

private theorem tag_exact (m : Mask) (b : Bool) (ok : live m = true) :
    allows (tag m) b = m.allows (glyphOf b) := by
  rcases m with ⟨a,l,h,t⟩
  decide +revert

private theorem accepted_live (m : Mask) (b : Bool) (ok : m.allows (glyphOf b) = true) : live m = true := by
  rcases m with ⟨a,l,h,t⟩
  decide +revert

def rawSummary (atlas : Atlas true) (graph : List (Fin n × Fin n)) (xs : List Observation) : Option (Partial n) := do
  let masks ← (embed graph).observationMasks atlas xs
  if (List.finRange n).all (fun i => live (masks.get i)) then return fun i => tag (masks.get i)
  else none

def Holds (bits : Fin n → Bool) : Option (Partial n) → Prop
  | none => False
  | some p => ∀ i, allows (p i) (bits i) = true

theorem rawSummary_exact {graph : List (Fin n × Fin n)} (atlas : Atlas true) (w : Program (embed graph) true) (xs : List Observation) :
    Holds (selectedOf w) (rawSummary atlas graph xs) ↔ w.Matches xs := by
  have glyph (i : Fin n) : glyphOf (selectedOf w i) = w.values.get i := by
    have moved := congrArg (fun p : Program (embed graph) true => p.values.get i) (chosen_selected w)
    exact (Vector.getElem_ofFn i.isLt).symm.trans moved
  rw [w.matches_iff,← (embed graph).observationMasks_exact atlas xs]
  unfold rawSummary
  cases result : (embed graph).observationMasks atlas xs with
  | none => rfl
  | some masks =>
    change Holds (selectedOf w) (if (List.finRange n).all (fun i => live (masks.get i)) then some (fun i => tag (masks.get i)) else none) ↔ _
    split
    · rename_i possible
      have good (i : Fin n) := List.all_eq_true.mp possible i (mem_finRange i)
      change (∀ i, allows (tag (masks.get i)) (selectedOf w i) = true) ↔ _
      simp only [fun i => tag_exact (masks.get i) (selectedOf w i) (good i),glyph]
    · rename_i denied
      constructor
      · exact False.elim
      · intro all
        apply denied
        apply List.all_eq_true.mpr
        intro i _
        apply accepted_live _ (selectedOf w i)
        rw [glyph]
        exact all i

abbrev summarize (atlas : Atlas true) (n : Nat) := @rawSummary n atlas []

theorem summarize_exact (atlas : Atlas true) (w : Program (EmptyGraph n) true) (xs : List Observation) :
    Holds (selectedOf w) (summarize atlas n xs) ↔ w.Matches xs := rawSummary_exact atlas w xs

def compatible (a b : Option (Partial n)) : Bool :=
  match a,b with
  | some p,some q =>
    (List.finRange n).all fun i => (allows (p i) false && allows (q i) false) ||
      (allows (p i) true && allows (q i) true)
  | _,_ => false

private theorem compatible_exact (a b : Option (Partial n)) :
    compatible a b = true ↔ ∃ bits, Holds bits a ∧ Holds bits b := by
  cases a with
  | none => simp [compatible,Holds]
  | some p =>
    cases b with
    | none => simp [compatible,Holds]
    | some q =>
      simp only [compatible,List.all_eq_true,Holds]
      constructor
      · intro good
        let bits (i : Fin n) := !(allows (p i) false && allows (q i) false)
        have both (i : Fin n) : allows (p i) (bits i) = true ∧ allows (q i) (bits i) = true := by
          have test := good i (mem_finRange i)
          cases u : allows (p i) false <;> cases v : allows (q i) false <;> simp_all [bits]
        exact ⟨bits,fun i => (both i).1,fun i => (both i).2⟩
      · rintro ⟨bits,pa,pb⟩ i _
        have both := And.intro (pa i) (pb i)
        cases h : bits i <;> simp_all

theorem compatible_suffix (atlas : Atlas true) (xs ys : List Observation) :
    compatible (summarize atlas n xs) (summarize atlas n ys) = true ↔ Feasible n (xs ++ ys) := by
  rw [compatible_exact]
  constructor
  · rintro ⟨bits,a,b⟩
    have valid : Independent [] bits := by simp [Independent]
    let w := chosenProgram [] bits valid
    have eq : selectedOf w = bits := selected_chosen [] bits valid
    rw [← eq,summarize_exact] at a b
    refine ⟨w,fun x h => ?_⟩
    exact (List.mem_append.mp h).elim (a x) (b x)
  · rintro ⟨w,h⟩
    refine ⟨selectedOf w,(summarize_exact atlas w xs).mpr ?_,(summarize_exact atlas w ys).mpr ?_⟩
    · exact fun x seen => h x (List.mem_append_left _ seen)
    · exact fun y seen => h y (List.mem_append_right _ seen)

/-- Pack the empty residual as the last label; all other labels are base-three words. -/
def pack : Option (Partial n) → Fin (3^n+1)
  | none => Fin.last _
  | some digits => ((NamedSeparatorGlue.boundaryCode 3 n).rank digits).castSucc

/-- Split off the final base-three digit, materializing each recovered digit once. -/
private def digits : (n : Nat) → Fin (3^n) → Vector (Fin 3) n
  | 0,_ => #v[]
  | n+1,key =>
    let parts := NamedTreeCounts.unrankPair (n := 3^n) (m := 3) key
    (digits n parts.1).push parts.2

private theorem digits_rank (p : Partial n) : digits n ((NamedSeparatorGlue.boundaryCode 3 n).rank p) = Vector.ofFn p := by
  induction n with
  | zero => apply Vector.ext; intro i h; omega
  | succ n ih =>
    change (digits n (NamedTreeCounts.unrankPair (NamedTreeCounts.rankPair
      ((NamedSeparatorGlue.boundaryCode 3 n).rank (fun i => p i.castSucc)) (p (Fin.last n)))).1).push
      (NamedTreeCounts.unrankPair (NamedTreeCounts.rankPair
        ((NamedSeparatorGlue.boundaryCode 3 n).rank (fun i => p i.castSucc)) (p (Fin.last n)))).2 = _
    rw [NamedTreeCounts.unrankPair_rankPair,ih]
    apply Vector.ext
    intro i h
    by_cases inside : i < n
    · simp [Vector.getElem_push_lt,inside,Vector.getElem_ofFn]
    · have same : i = n := by omega
      subst i
      simp [Vector.getElem_ofFn]
      rfl

def unpack (key : Fin (3^n+1)) : Option (Partial n) :=
  if h : key.val < 3^n then some (digits n ⟨key.val,h⟩).get else none

theorem unpack_pack (residual : Option (Partial n)) : unpack (pack residual) = residual := by
  cases residual with
  | none => simp [unpack,pack,Fin.last]
  | some p =>
    have fits := ((NamedSeparatorGlue.boundaryCode 3 n).rank p).isLt
    simp only [unpack,pack,Fin.coe_castSucc,dif_pos fits]
    rw [digits_rank]
    exact congrArg some (funext fun i => Vector.getElem_ofFn i.isLt)

/-- Exact finite label capacity for preserving feasibility under every finite suffix
    of physical observations. The input layout contains at least one independent name. -/
theorem suffix_capacity (i₀ : Fin n) (atlas : Atlas true) (labels : Nat) :
    (∃ (encode : List Observation → Fin labels) (answer : Fin labels → List Observation → Bool),
      ∀ xs ys, answer (encode xs) ys = true ↔ Feasible n (xs ++ ys)) ↔ 3^n+1 ≤ labels := by
  constructor
  · rintro ⟨encode,answer,correct⟩
    exact probe_lower i₀ encode (fun key i b => answer key [probe i b]) (fun xs i b => correct xs [probe i b])
  · intro room
    let encode := fun xs => Fin.castLE room (pack (summarize atlas n xs))
    let answer (key : Fin labels) (ys : List Observation) :=
      if h : key.val < 3^n+1 then compatible (unpack ⟨key.val,h⟩) (summarize atlas n ys) else false
    refine ⟨encode,answer,fun xs ys => ?_⟩
    have bound : (encode xs).val < 3^n+1 := (pack (summarize atlas n xs)).isLt
    simp only [answer,dif_pos bound]
    change compatible (unpack (pack (summarize atlas n xs))) (summarize atlas n ys) = true ↔ _
    rw [unpack_pack,compatible_suffix]

end CVLab.DelayedBlocks.Dense.Named.HistoryResidual
