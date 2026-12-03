import CVLab.HickersonOpenPanels

namespace CVLab.Hickerson.OpenReader

open OpenPanels

private def samples (sites : List Point) (o : Point) (g : Config) : List (Point × Bool) :=
  sites.map fun p => (p,g (add o p))

private theorem lookup_sample (sites : List Point) (o p : Point) (g : Config)
    (mem : p ∈ sites) : (samples sites o g).lookup p = some (g (add o p)) := by
  induction sites with
  | nil => contradiction
  | cons q qs ih =>
    by_cases same : p=q
    · subst q; simp [samples,List.lookup_cons]
    · have m : p ∈ qs := (List.mem_cons.mp mem).resolve_left same
      have h : (p == q) = false := beq_eq_false_iff_ne.mpr same
      simpa [samples,List.lookup_cons,h] using ih m

private def fitsPanel (bits : List (Point × Bool)) (localAnchor : Point) (a : Label) : Bool :=
  bits.all fun (q,bit) =>
    let p := add localAnchor q
    if p.2 < (alphabet.stride a).2 then bit == alphabet.draw a p else true

private theorem matches_iff (sites : List Point) (o localAnchor : Point) (g : Config) (a : Label) :
    fitsPanel (samples sites o g) localAnchor a = true ↔
      ∀ p ∈ sites, (add localAnchor p).2 < (alphabet.stride a).2 →
        g (add o p) = alphabet.draw a (add localAnchor p) := by
  simp only [fitsPanel,samples,List.all_map,List.all_eq_true,Function.comp_apply]
  constructor
  · intro ok p mem inside
    simpa [inside] using ok p mem
  · intro ok p mem
    split
    next inside => exact beq_iff_eq.mpr (ok p mem inside)
    next outside => rfl

private theorem find_unique (xs : List Label) (test : Label → Bool) (a : Label)
    (inside : a ∈ xs) (good : test a = true)
    (unique : ∀ b ∈ xs, test b = true → b=a) : xs.find? test = some a := by
  obtain ⟨b,h⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨a,inside,good⟩)
  have same := unique b (List.mem_of_find?_eq_some h) (List.find?_some h)
  simpa only [same] using h

private def labels := List.finRange 63

private def startWith (bits : List (Point × Bool)) (a : Label) : Bool :=
  fitsPanel bits (offset a) a &&
    seamAccepts a ((bits.lookup seamLeft).getD false) ((bits.lookup seamRight).getD false)

private def identify (marker : Point) (g : Config) : Option Label :=
  labels.find? (startWith (samples markerProbes marker g))

private theorem identify_exact (origin : Point) (a : Label) (xs : List Label)
    (legal : adjacent edge (a::xs)) (g : Config)
    (agree : ∀ p ∈ markerProbes, g (add (add origin (offset a)) p) =
      alphabet.render origin (a::xs) (add (add origin (offset a)) p)) :
    identify (add origin (offset a)) g = some a := by
  let marker := add origin (offset a)
  let bits := samples markerProbes marker g
  have rowsA : fitsPanel bits (offset a) a = true := by
    apply (matches_iff ..).mpr
    intro p mem inside
    rw [agree p mem,show add marker p = add origin (add (offset a) p) by simp [marker,add,Int.add_assoc]]
    exact alphabet.render_inside_head origin a xs _ inside
  have seamA :
      seamAccepts a ((bits.lookup seamLeft).getD false) ((bits.lookup seamRight).getD false) = true := by
    rw [lookup_sample _ _ _ _ seamLeft_listed,lookup_sample _ _ _ _ seamRight_listed]
    simp only [Option.getD_some,marker,agree _ seamLeft_listed,agree _ seamRight_listed]
    exact seam_exact origin a xs legal
  change labels.find? (startWith bits) = some a
  apply find_unique _ _ a (mem_finRange a) (by simp [startWith,rowsA,seamA])
  intro b _ pass
  apply Decidable.byContradiction
  intro different
  obtain ⟨rowsB,seamB⟩ := Bool.and_eq_true_iff.mp pass
  by_cases special : PanelDiscriminator.exceptional a b
  · have contradiction := seam_separates a b special _ _ seamA
    simp [contradiction] at seamB
  · obtain ⟨p,mem,ha,hb,apart⟩ := marker_witness a b (Ne.symm different) special
    exact apart (((matches_iff ..).mp rowsA p mem ha).symm.trans ((matches_iff ..).mp rowsB p mem hb))

private def snapshot (origin : Point) (g : Config) := samples tailProbes origin g

private def isLive (bits : List (Point × Bool)) : Bool := bits.any Prod.snd

private theorem live_exact (origin : Point) (a : Label) (xs : List Label) (g : Config)
    (agree : ∀ p ∈ tailProbes, g (add origin p) = alphabet.render origin (a::xs) (add origin p)) :
    isLive (snapshot origin g) = true := by
  obtain ⟨q,mem,inside,bit⟩ := tail_live a
  apply List.any_eq_true.mpr
  refine ⟨(q,g (add origin q)),List.mem_map.mpr ⟨q,mem,rfl⟩,?_⟩
  exact (agree q mem).trans ((alphabet.render_inside_head origin a xs q inside).trans bit)

private def successor (previous : Label) (bits : List (Point × Bool)) : Option Label :=
  (followers previous).find? (fitsPanel bits (0,0))

private theorem successor_exact (origin : Point) (prev a : Label) (xs : List Label)
    (allowed : edge prev a) (g : Config)
    (agree : ∀ p ∈ tailProbes, g (add origin p) = alphabet.render origin (a::xs) (add origin p)) :
    successor prev (snapshot origin g) = some a := by
  let bits := snapshot origin g
  have zero (p : Point) : add (0,0) p = p := by simp [add]
  have aOK : fitsPanel bits (0,0) a = true := by
    apply (matches_iff ..).mpr
    intro q mem inside
    rw [zero] at inside ⊢
    rw [agree q mem,alphabet.render_inside_head origin a xs q inside]
  apply find_unique _ _ a (List.contains_iff_mem.mp allowed) aOK
  intro b mem bOK
  apply Decidable.byContradiction
  intro different
  obtain ⟨q,hq,_,ha,hb,distinct⟩ := tail_witness prev a b allowed
    (List.contains_iff_mem.mpr mem) (Ne.symm different)
  have first := (matches_iff ..).mp aOK q hq (by simpa [zero] using ha)
  have second := (matches_iff ..).mp bOK q hq (by simpa [zero] using hb)
  exact distinct (by simpa [zero] using first.symm.trans second)

/-- One snapshot per following panel or at the stopping position. The
    snapshot is shared between the end test and all candidate checks. -/
def readTail (g : Config) (previous : Label) (origin : Point) (fuel : Nat) : Option (List Label) :=
  let bits := snapshot origin g
  if isLive bits then
    match fuel with
    | 0 => none
    | k+1 => do
      let a ← successor previous bits
      let xs ← readTail g a (add origin (alphabet.stride a)) k
      return a::xs
  else some []

/-- The word's next expected anchor is determined by the preceding panel.
    Include the final snapshot even for an empty continuation. -/
def tailSites (origin : Point) : List Label → List Point
  | [] => tailProbes.map (add origin)
  | a::xs => tailProbes.map (add origin) ++ tailSites (add origin (alphabet.stride a)) xs

private theorem tailSites_above (origin : Point) (xs : List Label) (p : Point)
    (mem : p ∈ tailSites origin xs) : origin.2 ≤ p.2 := by
  have nonneg : ∀ q ∈ tailProbes, 0 ≤ q.2 := fun q h =>
    of_decide_eq_true (List.all_eq_true.mp (by decide : tailProbes.all (fun t => decide (0 ≤ t.2)) = true) q h)
  have here (o : Point) : p ∈ tailProbes.map (add o) → o.2 ≤ p.2 := by
    intro listed
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp listed
    have := nonneg q hq
    dsimp [add]; omega
  induction xs generalizing origin with
  | nil => exact here origin mem
  | cons a xs ih =>
    rcases List.mem_append.mp mem with first | later
    · exact here origin first
    · have after := ih (add origin (alphabet.stride a)) later
      have height := alphabet.positive a
      change origin.2 + (alphabet.stride a).2 ≤ p.2 at after
      omega

theorem readTail_exact (g : Config) (prev : Label) (origin : Point) (fuel : Nat) (xs : List Label)
    (legal : adjacent edge (prev::xs)) (enough : xs.length ≤ fuel)
    (agree : ∀ p ∈ tailSites origin xs, g p = alphabet.render origin xs p) :
    readTail g prev origin fuel = some xs := by
  induction xs generalizing prev origin fuel with
  | nil =>
    have dark : isLive (snapshot origin g) = false := by
      apply List.any_eq_false.mpr
      intro e mem
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
      have atQ := agree (add origin q) (List.mem_map.mpr ⟨q,hq,rfl⟩)
      rw [atQ]
      simp [StackAlphabet.render,emptyConfig]
    cases fuel <;> simp [readTail,dark]
  | cons a xs ih =>
    cases fuel with
    | zero => simp at enough
    | succ k =>
      have localMatch (q : Point) (mem : q ∈ tailProbes) :
          g (add origin q) = alphabet.render origin (a::xs) (add origin q) :=
        agree _ (List.mem_append_left _ (List.mem_map.mpr ⟨q,mem,rfl⟩))
      let o := add origin (alphabet.stride a)
      have later (p : Point) (mem : p ∈ tailSites o xs) : g p = alphabet.render o xs p :=
        (agree p (List.mem_append_right _ mem)).trans
          (alphabet.render_after_prefix origin [a] xs p (tailSites_above o xs p mem))
      have rec := ih a o k legal.2 (by simpa using enough) later
      simp [readTail,live_exact origin a xs g localMatch,
        successor_exact origin prev a xs legal.1 g localMatch,rec,o]

/-- The caller supplies the first live site, the only geometric side
    information. Failure represents insufficient fuel or a rejected probe. -/
def read (marker : Point) (fuel : Nat) (g : Config) : Option (Point × List Label) :=
  match fuel with
  | 0 => none
  | k+1 => do
    let a ← identify marker g
    let origin := sub marker (offset a)
    let xs ← readTail g a (add origin (alphabet.stride a)) k
    return (origin,a::xs)

def sites (marker origin : Point) (a : Label) (xs : List Label) : List Point :=
  markerProbes.map (add marker) ++ tailSites (add origin (alphabet.stride a)) xs

theorem read_of_agree (origin marker : Point) (a : Label) (xs : List Label) (fuel : Nat)
    (legal : adjacent edge (a::xs)) (enough : (a::xs).length ≤ fuel)
    (first : TopMarker.IsFirst (alphabet.render origin (a::xs)) marker) (g : Config)
    (agree : ∀ p ∈ sites marker origin a xs, g p = alphabet.render origin (a::xs) p) :
    read marker fuel g = some (origin,a::xs) := by
  have markerEq := TopMarker.first_unique first (first_live a xs origin)
  subst marker
  cases fuel with
  | zero => simp at enough
  | succ k =>
    have init := identify_exact origin a xs legal g
      (fun q mem => agree _ (List.mem_append_left _ (List.mem_map.mpr ⟨q,mem,rfl⟩)))
    have oEq : sub (add origin (offset a)) (offset a) = origin := by
      apply Prod.ext <;> simp [add,sub]
    let o := add origin (alphabet.stride a)
    have tail := readTail_exact g a o k xs legal (by simpa using enough) (fun p mem =>
      (agree p (List.mem_append_right _ mem)).trans
        (alphabet.render_after_prefix origin [a] xs p (tailSites_above o xs p mem)))
    simp [read,init,oEq,tail,o]

theorem read_complete (origin marker : Point) (a : Label) (xs : List Label) (fuel : Nat)
    (legal : adjacent edge (a::xs)) (enough : (a::xs).length ≤ fuel)
    (first : TopMarker.IsFirst (alphabet.render origin (a::xs)) marker) :
    read marker fuel (alphabet.render origin (a::xs)) = some (origin,a::xs) :=
  read_of_agree origin marker a xs fuel legal enough first _ (fun _ _ => rfl)

theorem sites_length (marker origin : Point) (a : Label) (xs : List Label) :
    (sites marker origin a xs).length = 17+11*(a::xs).length := by
  have count (o : Point) (ys : List Label) : (tailSites o ys).length = 11*(ys.length+1) := by
    induction ys generalizing o with
    | nil => rfl
    | cons b ys ih =>
      simp only [tailSites,List.length_append,List.length_map,List.length_cons,ih]
      change 11+11*(ys.length+1) = _
      omega
  simp [sites,count,List.length_cons,markerProbes] <;> omega

theorem readTail_sound (g : Config) (prev : Label) (origin : Point) (fuel : Nat) (xs : List Label)
    (found : readTail g prev origin fuel = some xs) :
    xs.length ≤ fuel ∧ adjacent edge (prev::xs) := by
  induction fuel generalizing prev origin xs with
  | zero =>
    by_cases top : isLive (snapshot origin g) = true
    · simp [readTail,top] at found
    · have empty := Option.some.inj (by simpa [readTail,top] using found : some [] = some xs)
      subst xs
      exact ⟨Nat.zero_le _,trivial⟩
  | succ k ih =>
    by_cases top : isLive (snapshot origin g) = true
    · cases hit : successor prev (snapshot origin g) with
      | none => simp [readTail,top,hit,bind,Option.bind] at found
      | some a =>
        have allowed : edge prev a := List.contains_iff_mem.mpr (List.mem_of_find?_eq_some hit)
        cases read : readTail g a (add origin (alphabet.stride a)) k with
        | none => simp [readTail,top,hit,read,bind,Option.bind] at found
        | some tail =>
          have eq : a::tail = xs := Option.some.inj (by simpa [readTail,top,hit,read,bind,Option.bind] using found)
          subst xs
          obtain ⟨len,valid⟩ := ih _ _ _ read
          exact ⟨Nat.succ_le_succ len,allowed,valid⟩
    · have empty := Option.some.inj (by simpa [readTail,top] using found : some [] = some xs)
      subst xs
      exact ⟨Nat.zero_le _,trivial⟩

/-- Successful recognition on an arbitrary oracle provides a bounded,
    syntactically admissible word. Physical recovery still uses the input promise. -/
theorem read_sound (marker : Point) (fuel : Nat) (g : Config) (origin : Point) (word : List Label)
    (found : read marker fuel g = some (origin,word)) :
    word ≠ [] ∧ word.length ≤ fuel ∧ adjacent edge word := by
  cases fuel with
  | zero => contradiction
  | succ k =>
    cases hit : identify marker g with
    | none => simp [read,hit,bind,Option.bind] at found
    | some a =>
      let o := sub marker (offset a)
      cases tail : readTail g a (add o (alphabet.stride a)) k with
      | none => simp [read,hit,tail,o,bind,Option.bind] at found
      | some xs =>
        have eq : a::xs = word := congrArg Prod.snd
          (Option.some.inj (by simpa [read,hit,tail,o,bind,Option.bind] using found : some (o,a::xs) = some (origin,word)))
        subst word
        have ⟨len,adj⟩ := readTail_sound g a _ k xs tail
        exact ⟨by simp,Nat.succ_le_succ len,adj⟩

/-- A single read from the shared first live site proves joint injectivity
    in both the absolute anchor and the unrestricted legal panel word. -/
theorem render_eq_iff (o p : Point) (a b : Label) (xs ys : List Label)
    (ha : adjacent edge (a::xs)) (hb : adjacent edge (b::ys)) :
    alphabet.render o (a::xs) = alphabet.render p (b::ys) ↔ o=p ∧ a::xs=b::ys := by
  constructor
  · intro equal
    let marker := add o (offset a)
    let fuel := max (a::xs).length (b::ys).length
    have firstA := first_live a xs o
    have firstB : TopMarker.IsFirst (alphabet.render p (b::ys)) marker := equal ▸ firstA
    have left := read_complete o marker a xs fuel ha (Nat.le_max_left ..) firstA
    have right := read_complete p marker b ys fuel hb (Nat.le_max_right ..) firstB
    rw [equal,right] at left
    exact Prod.mk.injEq .. |>.mp (Option.some.inj left.symm)
  · rintro ⟨rfl,word⟩
    exact congrArg (alphabet.render o) word

end CVLab.Hickerson.OpenReader
