import CVLab.HickersonPanelDiscriminator

namespace CVLab.Hickerson.WordReader

open PanelDiscriminator

private def candidates : Option Label → List Label
  | none => (List.finRange 63).filter starts
  | some prev => followers prev

private theorem mem_candidates (prev : Option Label) (a : Label) :
    a ∈ candidates prev ↔ Before prev a := by
  cases prev with
  | none => simp [candidates,Before,mem_finRange]
  | some p => exact List.contains_iff_mem.symm

private def capped : Option Label → Bool
  | none => false
  | some p => finishes p

private def acceptsSeam : Option Label → Label → Bool → Bool
  | some _, _, _ => true
  | none, a, bit => (a != 4 || !bit) && (a != 10 || bit)

/-- Each sampled bit is shared across the tests for the current candidates. -/
private def matchRow (bits : List (Point × Bool)) (a : Label) : Bool :=
  bits.all fun (p,b) => if 0 ≤ p.2 ∧ p.2 < (alphabet.stride a).2 then b == alphabet.draw a p else true

private def samples (o : Point) (g : Config) :=
  samplePoints.map fun p => (p,g (add o p))

private def seamBit (prev : Option Label) (o : Point) (g : Config) :=
  prev.isNone && g (add o (-1,5))

private def guess (prev : Option Label) (bits : List (Point × Bool)) (seam : Bool) : Option Label :=
  (candidates prev).find? fun a => matchRow bits a && acceptsSeam prev a seam

private theorem match_iff (o : Point) (g : Config) (a : Label) :
    matchRow (samples o g) a = true ↔
      ∀ p ∈ samplePoints, 0 ≤ p.2 → p.2 < (alphabet.stride a).2 → g (add o p) = alphabet.draw a p := by
  simp only [matchRow,samples,List.all_map,List.all_eq_true,Function.comp_apply]
  constructor
  · intro every p mem lo hi
    simpa [lo,hi] using every p mem
  · intro every p mem
    split
    next h => exact beq_iff_eq.mpr (every p mem h.1 h.2)
    next => rfl

private def localSites (prev : Option Label) : List Point :=
  if prev.isNone then (-1,5)::samplePoints else samplePoints

private theorem guess_exact (prev : Option Label) (o : Point) (g : Config) (a : Label) (xs : List Label)
    (allowed : Before prev a) (closed : TailLegal a xs)
    (same : ∀ p ∈ localSites prev, g (add o p) = alphabet.render o (a::xs) (add o p)) :
    guess prev (samples o g) (seamBit prev o g) = some a := by
  let seam := prev.isNone && g (add o (-1,5))
  let test b := matchRow (samples o g) b && acceptsSeam prev b seam
  have rowOK : matchRow (samples o g) a = true := by
    apply (match_iff ..).mpr
    intro p mem _ hi
    have here : p ∈ localSites prev := by cases prev <;> simp [localSites,mem]
    exact (same p here).trans (alphabet.render_inside_head o a xs p hi)
  have special : acceptsSeam prev a seam = true := by
    cases prev with
    | some _ => rfl
    | none =>
      have atSeam := same (-1,5) List.mem_cons_self
      by_cases four : a=4
      · subst a; simp [acceptsSeam,seam,atSeam,read_four]
      · by_cases ten : a=10
        · subst a; simp [acceptsSeam,seam,atSeam,read_ten xs closed]
        · simp [acceptsSeam,seam,four,ten]
  have aPass : test a = true := by simp [test,rowOK,special]
  have found := List.find?_isSome.mpr ⟨a,(mem_candidates prev a).mpr allowed,aPass⟩
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp found
  have admissible := (mem_candidates prev b).mp (List.mem_of_find?_eq_some hb)
  have bPass := Bool.and_eq_true_iff.mp (List.find?_some (p := test) hb)
  have unique : b = a := by
    apply Decidable.byContradiction
    intro diff
    have conflict (probe : (panelProbe b a).isSome = true) : False := by
      obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp probe
      obtain ⟨mem,low,bi,ai,ne⟩ := panelProbe_spec hp
      exact ne (((match_iff ..).mp bPass.1 p mem low bi).symm.trans ((match_iff ..).mp rowOK p mem low ai))
    cases prev with
    | some previous => exact conflict (follower_probe previous b a admissible allowed diff)
    | none =>
      have atSeam := same (-1,5) List.mem_cons_self
      by_cases ex : exceptional b a
      · rcases ex with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
          simp_all [acceptsSeam,seam,read_four,read_ten]
      · exact conflict (start_probe b a admissible allowed diff ex)
  subst b
  exact hb

private theorem nonnegative {prev : Option Label} {p : Point} (mem : p ∈ localSites prev) : 0 ≤ p.2 := by
  have ok : samplePoints.all (fun z => decide (0 ≤ z.2)) = true := by decide
  have main (mem : p ∈ samplePoints) := of_decide_eq_true (List.all_eq_true.mp ok p mem)
  cases prev with
  | some a => exact main mem
  | none =>
    rcases List.mem_cons.mp mem with rfl | e
    · decide
    · exact main e

private def auditRow (prev : Option Label) (bits : List (Point × Bool)) (seam : Bool) (expected : Point → Bool) :=
  (bits.all fun (p,b) => b == expected p) && (prev.isSome || seam == expected (-1,5))

private theorem audit_iff (prev : Option Label) (o : Point) (g : Config) (expected : Point → Bool) :
    auditRow prev (samples o g) (seamBit prev o g) expected = true ↔
    ∀ p ∈ localSites prev, g (add o p) = expected p := by
  cases prev <;> simp [auditRow,samples,seamBit,localSites,List.all_eq_true,and_comm]

/-- Evaluate a single replay bit directly, stopping at its owning panel. -/
private def renderedBit (p o : Point) : List Label → Bool
  | [] => false
  | a::xs => if p.2 < o.2 + (alphabet.stride a).2 then alphabet.draw a (sub p o)
    else renderedBit p (add o (alphabet.stride a)) xs

private theorem renderedBit_exact (p o : Point) (xs : List Label) :
    renderedBit p o xs = alphabet.render o xs p := by
  induction xs generalizing o with
  | nil => rfl
  | cons a xs ih => simp [renderedBit,StackAlphabet.render,joinRows,shift,ih]

/-- A successful cap costs no query. At each panel, guess and the subsequent
    replay share the same snapshot. Replay only visits the reconstructed suffix
    and stops as soon as it reaches the row of the probe. -/
private def scan (g : Config) (prev : Option Label) (o : Point) : Nat → Option (List Label)
  | 0 => if capped prev then some [] else none
  | fuel+1 => if capped prev then some [] else
    let bits := samples o g
    let seam := seamBit prev o g
    do
      let a ← guess prev bits seam
      let rest ← scan g (some a) (add o (alphabet.stride a)) fuel
      let word := a::rest
      if auditRow prev bits seam (fun p => renderedBit (add o p) o word) then some word else none

private def Valid (prev : Option Label) : List Label → Prop
  | [] => capped prev = true
  | a::xs => Before prev a ∧ TailLegal a xs

private theorem step_valid {a : Label} (xs : List Label) (closed : TailLegal a xs) : Valid (some a) xs := by
  cases xs <;> exact closed

/-- Sites read in each reached panel, in traversal order. -/
private def sitesFrom (prev : Option Label) (o : Point) : List Label → List Point
  | [] => []
  | a :: xs => (localSites prev).map (add o) ++ sitesFrom (some a) (add o (alphabet.stride a)) xs

def sites (origin : Point) (word : List Label) : List Point := sitesFrom none origin word

theorem sites_length (origin : Point) (a : Label) (xs : List Label) :
    (sites origin (a::xs)).length = 10*(a::xs).length+1 := by
  have tail (prev : Label) (o : Point) (ys : List Label) :
      (sitesFrom (some prev) o ys).length = 10*ys.length := by
    induction ys generalizing prev o with
    | nil => rfl
    | cons b ys ih =>
      simp only [sitesFrom,List.length_append,List.length_map,ih,List.length_cons,Nat.mul_add]
      change 10 + 10*ys.length = _
      omega
  simp only [sites,sitesFrom,List.length_append,List.length_map,tail,List.length_cons,Nat.mul_add]
  change 11+10*xs.length = _
  omega

private theorem above {prev : Option Label} {o p : Point} {xs : List Label}
    (sampled : p ∈ sitesFrom prev o xs) : o.2 ≤ p.2 := by
  induction xs generalizing prev o with
  | nil => contradiction
  | cons a xs ih =>
    rcases List.mem_append.mp sampled with here | later
    · obtain ⟨q,h,rfl⟩ := List.mem_map.mp here
      have := nonnegative h
      dsimp [add]; omega
    · have next := ih later
      have := alphabet.positive a
      dsimp [add] at next
      omega

private theorem scan_complete (fuel : Nat) (g : Config) (prev : Option Label) (o : Point) (xs : List Label)
    (ok : Valid prev xs) (size : xs.length ≤ fuel) (same : ∀ p ∈ sitesFrom prev o xs, g p = alphabet.render o xs p) : scan g prev o fuel = some xs := by
  induction fuel generalizing prev o xs with
  | zero =>
    have nil : xs=[] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    simp [scan,show capped prev = true from ok]
  | succ fuel ih =>
    cases xs with
    | nil => simp [scan,show capped prev = true from ok]
    | cons a xs =>
      obtain ⟨allow,closed⟩ := ok
      have more : capped prev = false := by
        cases prev with
        | none => rfl
        | some p =>
          apply Bool.eq_false_iff.mpr
          exact fun endCap => finish_no_edge p a endCap allow
      rw [scan,if_neg (by simp [more])]
      dsimp only
      have row (p : Point) (h : p ∈ localSites prev) :=
        same (add o p) (List.mem_append_left _ (List.mem_map.mpr ⟨p,h,rfl⟩))
      have suffix (p : Point) (h : p ∈ sitesFrom (some a) (add o (alphabet.stride a)) xs) :=
        (same p (List.mem_append_right _ h)).trans (alphabet.render_after_prefix o [a] xs p (above h))
      rw [guess_exact prev o g a xs allow closed row]
      have audited := (audit_iff prev o g (fun p => alphabet.render o (a::xs) (add o p))).mpr
        row
      simp [renderedBit_exact,ih (some a) _ xs (step_valid xs closed) (by simpa using size) suffix,audited]

private theorem scan_sound (fuel : Nat) (g : Config) (prev : Option Label) (o : Point) (xs : List Label)
    (found : scan g prev o fuel = some xs) : Valid prev xs ∧ xs.length ≤ fuel ∧
      ∀ p ∈ sitesFrom prev o xs, g p = alphabet.render o xs p := by
  induction fuel generalizing prev o xs with
  | zero =>
    unfold scan at found
    split at found
    next h => cases found; exact ⟨h,Nat.zero_le _,by simp [sitesFrom]⟩
    next => contradiction
  | succ fuel ih =>
    rw [scan] at found
    split at found
    next h => cases found; exact ⟨h,Nat.zero_le _,by simp [sitesFrom]⟩
    next =>
      dsimp only at found
      cases hg : guess prev (samples o g) (seamBit prev o g) with
      | none => simp [hg] at found
      | some a =>
        have before := (mem_candidates prev a).mp (List.mem_of_find?_eq_some hg)
        cases hs : scan g (some a) (add o (alphabet.stride a)) fuel with
        | none => simp [hg,hs] at found
        | some rest =>
          simp only [hg,hs,bind,Option.bind] at found
          split at found
          next checked =>
            have eq := Option.some.inj found
            subst xs
            obtain ⟨v,bound,agree⟩ := ih (some a) _ rest hs
            have closed : TailLegal a rest := by cases rest <;> exact v
            refine ⟨⟨before,closed⟩,Nat.succ_le_succ bound,?_⟩
            intro p mem
            rcases List.mem_append.mp mem with here | later
            · obtain ⟨q,inside,rfl⟩ := List.mem_map.mp here
              exact ((audit_iff ..).mp checked q inside).trans (renderedBit_exact ..)
            · exact (agree p later).trans (alphabet.render_after_prefix o [a] rest p (above later)).symm
          next => contradiction

/-- Decoding has a finite budget even for a plane outside the language. -/
def read (origin : Point) (fuel : Nat) (grid : Config) : Option (List Label) := scan grid none origin fuel

theorem read_complete (origin : Point) (fuel : Nat) (a : Label) (xs : List Label)
    (ok : Legal a xs) (size : (a::xs).length ≤ fuel) :
    read origin fuel (alphabet.render origin (a::xs)) = some (a::xs) :=
  scan_complete fuel _ none origin (a::xs) ok size (fun _ _ => rfl)

theorem read_sound (origin : Point) (fuel : Nat) (grid : Config) {w : List Label}
    (h : read origin fuel grid = some w) :
    (∃ a xs, w=a::xs ∧ Legal a xs) ∧ w.length ≤ fuel ∧ ∀ p ∈ sites origin w, grid p = alphabet.render origin w p := by
  obtain ⟨v,len,agree⟩ := scan_sound fuel grid none origin w h
  refine ⟨?_,len,agree⟩
  cases w with
  | nil => contradiction
  | cons a xs => exact ⟨a,xs,rfl,v⟩

/-- The finite transcript fully characterizes this reader on any oracle.
    Agreement away from these sites is unnecessary. -/
theorem read_iff (origin : Point) (fuel : Nat) (grid : Config) (a : Label) (xs : List Label) :
    read origin fuel grid = some (a::xs) ↔
      Legal a xs ∧ (a::xs).length ≤ fuel ∧
      ∀ p ∈ sites origin (a::xs), grid p = alphabet.render origin (a::xs) p := by
  constructor
  · intro h
    exact scan_sound fuel grid none origin (a::xs) h
  · rintro ⟨ok,size,agreement⟩
    exact scan_complete fuel grid none origin (a::xs) ok size agreement

end CVLab.Hickerson.WordReader
