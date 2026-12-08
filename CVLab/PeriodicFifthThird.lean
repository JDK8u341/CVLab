import CVLab.PeriodicFifthCenterInverse

namespace CVLab.PeriodicColumns.FifthThird

open TrailInverse (Branch)
open FifthCenterInverse (Request)

def seedWidthSeven (row : Row p) (start : Int) : Bool :=
  leadingRow row 3 (start+3) && !row (residue p (start+7))

private theorem seedWidthSeven_iff (row : Row p) (start : Int) :
    seedWidthSeven row start = true ↔
      (∀ x : Int, start ≤ x → x < start+7 → row (residue p x) = true) ∧
      row (residue p (start+7)) = false := by
  simp only [seedWidthSeven,Bool.and_eq_true,Bool.not_eq_true',leadingRow_iff]
  exact ⟨fun ⟨all,dead⟩ => ⟨fun x lo hi => all x (by omega) (by omega),dead⟩,
    fun ⟨all,dead⟩ => ⟨fun x lo hi => all x (by omega) (by omega),dead⟩⟩

private theorem previous_pulse_dark (row : Row p) (z : Int) (hole : row (residue p z) = false) :
    fifthPulse (fun x => row (residue p x)) (z+1) = false := by
  have position : z+1+(-2)+1 = z := by omega
  simp [fifthPulse,holeSide,rowErode,position,hole]

/-- If the initial left neighbor of the target is dead, the target is dark at age eight. -/
theorem first_dark (row : Row p) (high : Bool) (x : Int) (hole : row (residue p (x-1)) = false) :
    (fifthReplay (planarRule high) (fun y => row (residue p y)) 8).2 x = false := by
  let seed := fun y => row (residue p y)
  obtain ⟨branch,matched⟩ := Branch.exists_matches row x
  cases branch with
  | uniform =>
    have impossible := (matched _).symm.trans hole
    contradiction
  | hole => simpa using fifth_hole_trace high seed x matched 8
  | run l r lp rp =>
    obtain ⟨_,last,inside⟩ := matched
    have live (y : Int) (lo : x ≤ y) (hi : y < x+r.val) : seed y = true := inside y (by omega) hi
    let run := FifthRunProgram.ofSeed seed x r.val
    have read := FifthRunProgram.read_exact seed high x r.val 8 ⟨0,rp⟩ live hole last
    change run.read high 8 ⟨0,rp⟩ = _ at read
    rw [run.readEight_prefix _ _ (by change (0 : Nat) < 3; decide)] at read
    simpa only [Int.ofNat_zero,Int.add_zero] using read.symm

private theorem crossing_age_exact (row : Row p) (high eighth : Bool) (z : Int)
    (anchor : row (residue p z) = false) (next : row (residue p (z+1)) = false) :
    (fifthReplay (planarRule high) (fun y => row (residue p y)) (if eighth then 8 else 7)).2 (z+3) =
      seedWidthSeven row (z+2) := by
  let seed := fun y => row (residue p y)
  let x := z+3
  let age := if eighth then 8 else 7
  obtain ⟨branch,matched⟩ := Branch.exists_matches row x
  cases branch with
  | uniform =>
    have impossible := (matched _).symm.trans anchor
    contradiction
  | hole =>
    have bit := fifth_hole_trace high seed x matched age
    have width : seedWidthSeven row (z+2) = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      have bit := ((seedWidthSeven_iff row _).mp yes).1 x (by dsimp [x]; omega) (by dsimp [x]; omega)
      change row (residue p x) = false at matched
      rw [matched] at bit
      contradiction
    have late : age ≠ 5 := by cases eighth <;> decide
    simpa only [if_neg late,x,width] using bit
  | run l r lp rp =>
    obtain ⟨start,finish,inside⟩ := matched
    by_cases previous : row (residue p (z+2)) = false
    · have bit : (fifthReplay (planarRule high) seed age).2 x = false := by
        cases eighth
        · have dark := FifthEdgeInverse.firstCell_seven row high (z+2) false previous
          simpa only [FifthEdgeInverse.toward,Bool.false_eq_true,if_false,show z+2+1 = z+3 by omega] using dark
        · exact first_dark row high x (by simpa only [x,show z+3-1 = z+2 by omega] using previous)
      rw [bit]
      apply Eq.symm
      apply Bool.eq_false_iff.mpr
      intro yes
      have bad := ((seedWidthSeven_iff row _).mp yes).1 (z+2) (by omega) (by omega)
      rw [previous] at bad
      contradiction
    have two : l.val = 2 := by
      by_cases close : l.val < 2
      · have near : l.val = 1 := by omega
        have dead := start
        rw [near] at dead
        change row (residue p (x-1)) = false at dead
        exact False.elim (previous (by simpa only [x,show z+3-1 = z+2 by omega] using dead))
      by_cases far : 2 < l.val
      · have clash := inside (z+1) (by dsimp [x]; omega) (by dsimp [x]; omega)
        rw [next] at clash
        contradiction
      omega
    let w := 1+r.val
    have all (y : Int) (lo : z+2 ≤ y) (hi : y < z+2+w) : seed y = true :=
      inside y (by dsimp [x]; omega) (by dsimp [w,x] at *; omega)
    have left : seed (z+2-1) = false := by simpa only [show z+2-1 = z+1 by omega] using next
    have right : seed (z+2+w) = false := by
      simpa only [show z+2+(w : Int) = x+r.val by dsimp [w,x]; omega] using finish
    let run := FifthRunProgram.ofSeed seed (z+2) w
    let i : Fin w := ⟨1,by dsimp [w]; omega⟩
    have read := FifthRunProgram.read_exact seed high (z+2) w age i all left right
    change run.read high age i = (fifthReplay (planarRule high) seed age).2 (z+2+1) at read
    have second : run.read high age i = secondSevenBit w run.leftPulse := by
      cases eighth
      · exact run.readSeven_prefix high i (by change (1 : Nat) < 2; decide)
      · exact run.readEight_prefix high i (by change (1 : Nat) < 3; decide)
    rw [second,show z+2+1 = z+3 by omega] at read
    change secondSevenBit w (fifthPulse seed (z+2-1)) = _ at read
    rw [show z+2-1 = z+1 by omega,previous_pulse_dark row z anchor] at read
    rw [← read]
    apply Bool.eq_iff_iff.mpr
    have width : w = 7 ↔ seedWidthSeven row (z+2) = true := by
      rw [seedWidthSeven_iff]
      constructor
      · intro eq
        exact ⟨fun y lo hi => all y lo (by omega),by simpa only [eq] using right⟩
      · rintro ⟨alive,dead⟩
        by_cases shorter : w < 7
        · have bad := alive (z+2+w) (by omega) (by omega)
          change seed (z+2+w) = true at bad
          rw [right] at bad
          contradiction
        by_cases longer : 7 < w
        · have bad := all (z+2+7) (by omega) (by omega)
          change seed (z+2+7) = false at dead
          rw [dead] at bad
          contradiction
        omega
    by_cases exactWidth : w = 7
    · simp [secondSevenBit,exactWidth,width.mp exactWidth]
    · by_cases five : w = 5 <;> simp [secondSevenBit,five,exactWidth,← width]

/-- Two consecutive holes eliminate the left pulse at the start of the next run.
The third column is live at age eight exactly when that next run has width seven. -/
theorem crossing_exact (row : Row p) (high : Bool) (z : Int)
    (anchor : row (residue p z) = false) (next : row (residue p (z+1)) = false) :
    (fifthReplay (planarRule high) (fun y => row (residue p y)) 8).2 (z+3) =
      seedWidthSeven row (z+2) :=
  crossing_age_exact row high true z anchor next

/-- The crossing query reduces to the existing age-seven observation. -/
theorem crossing_to_seven (row : Row p) (high : Bool) (z : Int)
    (anchor : row (residue p z) = false) (next : row (residue p (z+1)) = false) :
    (fifthReplay (planarRule high) (fun y => row (residue p y)) 8).2 (z+3) =
      (fifthReplay (planarRule high) (fun y => row (residue p y)) 7).2 (z+3) :=
  (crossing_exact row high z anchor next).trans (crossing_age_exact row high false z anchor next).symm

/-- The two ways a third-column observation can light, with no run-width guard. -/
theorem read_exact (q : Request) (row : Row p) (high : Bool)
    (anchor : row (residue p q.anchor) = false) :
    q.readFor row high =
      if !row (residue p (q.anchor+1)) then seedWidthSeven row (q.anchor+2)
      else if leadingRow row 2 (q.anchor+3) && !row (residue p (q.anchor+6)) then
        fifthPulse (fun y => row (residue p y)) q.anchor ||
          fifthPulse (fun y => row (residue p y)) (q.anchor+6)
      else false := by
  have width : (leadingRow row 2 (q.anchor+3) && !row (residue p (q.anchor+6))) = true ↔ q.Guard row := by
    simp only [Bool.and_eq_true,Bool.not_eq_true',leadingRow_iff,Request.Guard]
    exact ⟨fun ⟨all,dead⟩ => ⟨anchor,dead,fun x lo hi => all x (by omega) (by omega)⟩,
      fun ⟨_,dead,all⟩ => ⟨fun x lo hi => all x (by omega) (by omega),dead⟩⟩
  cases first : row (residue p (q.anchor+1))
  · simpa only [first,Bool.not_false,if_true] using crossing_exact row high q.anchor anchor first
  · simp only [first,Bool.not_true,Bool.false_eq_true,if_false]
    by_cases five : q.Guard row
    · rw [if_pos (width.mpr five)]
      exact q.read_exact row high five
    · rw [if_neg (fun h => five (width.mp h))]
      cases second : row (residue p (q.anchor+2))
      · have bit := first_dark row high (q.anchor+3) (by simpa only [show q.anchor+3-1 = q.anchor+2 by omega] using second)
        exact bit
      cases third : row (residue p (q.anchor+3))
      · simpa only [show (8 : Nat) ≠ 5 by decide,if_false] using
          fifth_hole_trace high (fun y => row (residue p y)) (q.anchor+3) third 8
      · have inRun : q.Prefix row := by
          refine ⟨anchor,?_⟩
          intro x lo hi
          have atCell : x = q.anchor+1 ∨ x = q.anchor+2 ∨ x = q.anchor+3 := by omega
          rcases atCell with rfl | rfl | rfl <;> assumption
        exact Bool.eq_false_iff.mpr (fun lit => five (q.guard_if_live row high inRun lit))

/-- Which of the first three columns reaches or follows the next seed hole. -/
inductive Route
  | withinRun
  | acrossFirst
  | acrossSecond
  | atThird
  deriving DecidableEq

structure Routed where
  request : Request
  route : Route

private def seedProbe (x : Int) (live : Bool) : ThreeLines.Reading :=
  .outer ⟨x,⟨0,false,live,false⟩⟩

private theorem seedProbe_exact (row : Row p) (x : Int) (live : Bool) :
    (seedProbe x live).readFor life row = row (residue p x) :=
  FifthPulseInverse.seedReading_exact ⟨x,live,false⟩ row

private theorem seedProbe_live (x : Int) (live : Bool) : (seedProbe x live).live = live := rfl

def Routed.admits (q : Routed) : Bool :=
  match q.route with
  | .withinRun | .acrossFirst => true
  | .acrossSecond | .atThird => !q.request.live

def Routed.probes (q : Routed) : List ThreeLines.Reading :=
  let z := q.request.anchor
  match q.route with
  | .withinRun => []
  | .acrossFirst => [seedProbe z false]
  | .acrossSecond => [seedProbe z false,seedProbe (z+1) true,seedProbe (z+2) false]
  | .atThird => [seedProbe z false,seedProbe (z+1) true,seedProbe (z+2) true,seedProbe (z+3) false]

def Routed.across (q : Routed) : Option FifthMixedInverse.Request :=
  match q.route with
  | .acrossFirst => some ⟨q.request.anchor+1,.secondAtSeven,q.request.live,false,q.request.upper⟩
  | _ => none

def Routed.center (q : Routed) : Option Request :=
  match q.route with
  | .withinRun => some q.request
  | _ => none

def Routed.Guard (q : Routed) (row : Row p) : Prop :=
  let z := q.request.anchor
  row (residue p z) = false ∧
    match q.route with
    | .withinRun => ∀ x : Int, z+1 ≤ x → x ≤ z+3 → row (residue p x) = true
    | .acrossFirst => row (residue p (z+1)) = false
    | .acrossSecond => row (residue p (z+1)) = true ∧ row (residue p (z+2)) = false
    | .atThird => row (residue p (z+1)) = true ∧ row (residue p (z+2)) = true ∧ row (residue p (z+3)) = false

theorem some_route (q : Request) (row : Row p) (anchor : row (residue p q.anchor) = false) :
    ∃ route : Route, (Routed.mk q route).Guard row := by
  cases first : row (residue p (q.anchor+1))
  · exact ⟨.acrossFirst,anchor,first⟩
  cases second : row (residue p (q.anchor+2))
  · exact ⟨.acrossSecond,anchor,first,second⟩
  cases third : row (residue p (q.anchor+3))
  · exact ⟨.atThird,anchor,first,second,third⟩
  refine ⟨.withinRun,anchor,?_⟩
  intro x lo hi
  change q.anchor+1 ≤ x at lo
  change x ≤ q.anchor+3 at hi
  have atCell : x = q.anchor+1 ∨ x = q.anchor+2 ∨ x = q.anchor+3 := by omega
  rcases atCell with rfl | rfl | rfl <;> assumption

private def Routed.Fits (q : Routed) (row : Row p) (high : Bool) : Prop :=
  q.Guard row ∧ q.request.readFor row high = q.request.live

private theorem Routed.lower_exact (q : Routed) (row : Row p) (high : Bool) :
    q.Fits row high ↔ q.admits = true ∧
      ThreeLines.Fits q.probes row ∧
      (∀ req ∈ q.across.toList, row (residue p req.anchor) = false ∧ req.readFor row high = req.live) ∧
      (∀ req ∈ q.center.toList, req.Prefix row ∧ req.readFor row high = req.live) := by
  rcases q with ⟨q,route⟩
  cases route
  · simp [Routed.Fits,Routed.Guard,Routed.admits,Routed.probes,Routed.across,Routed.center,
      Request.Prefix,ThreeLines.Fits]
  · have same (a : row (residue p q.anchor) = false) (b : row (residue p (q.anchor+1)) = false) :
        q.readFor row high = (FifthMixedInverse.Request.mk (q.anchor+1) .secondAtSeven q.live false q.upper).readFor row high := by
      change _ = (fifthReplay (planarRule high) (fun x => row (residue p x)) 7).2 (q.anchor+1+2)
      rw [show q.anchor+1+2 = q.anchor+3 by omega]
      exact crossing_to_seven row high q.anchor a b
    simp only [Routed.Fits,Routed.Guard,Routed.admits,Routed.probes,Routed.across,Routed.center,ThreeLines.Fits,
      Option.toList,List.mem_singleton,List.not_mem_nil,false_implies,forall_const,forall_eq,true_and,and_true,
      seedProbe_exact]
    exact ⟨fun ⟨⟨a,b⟩,bit⟩ => ⟨a,⟨b,(same a b).symm.trans bit⟩,fun _ => trivial⟩,
      fun ⟨a,⟨b,bit⟩,_⟩ => ⟨⟨a,b⟩,(same a b).trans bit⟩⟩
  · have dark (b : row (residue p (q.anchor+2)) = false) : q.readFor row high = false := by
      simpa only [Request.readFor,show q.anchor+3-1 = q.anchor+2 by omega] using
        first_dark row high (q.anchor+3) (by simpa only [show q.anchor+3-1 = q.anchor+2 by omega] using b)
    simp [Routed.Fits,Routed.Guard,Routed.admits,Routed.probes,Routed.across,Routed.center,ThreeLines.Fits,
      seedProbe_exact,seedProbe_live]
    exact ⟨fun ⟨⟨a,b,c⟩,bit⟩ => ⟨bit.symm.trans (dark c),a,b,c⟩,
      fun ⟨off,a,b,c⟩ => ⟨⟨a,b,c⟩,(dark c).trans off.symm⟩⟩
  · have dark (c : row (residue p (q.anchor+3)) = false) : q.readFor row high = false := by
      simpa only [Request.readFor,show (8 : Nat) ≠ 5 by decide,if_false] using
        fifth_hole_trace high (fun x => row (residue p x)) (q.anchor+3) c 8
    simp [Routed.Fits,Routed.Guard,Routed.admits,Routed.probes,Routed.across,Routed.center,ThreeLines.Fits,
      seedProbe_exact,seedProbe_live]
    exact ⟨fun ⟨⟨a,b,c,d⟩,bit⟩ => ⟨bit.symm.trans (dark d),a,b,c,d⟩,
      fun ⟨off,a,b,c,d⟩ => ⟨⟨a,b,c,d⟩,(dark d).trans off.symm⟩⟩

def RoutedFits (readings : List ThreeLines.Reading) (mixed : List FifthMixedInverse.Request)
    (requests : List Routed) (row : Row p) (high : Bool) : Prop :=
  ThreeLines.Fits readings row ∧
    (∀ req ∈ mixed, row (residue p req.anchor) = false ∧ req.readFor row high = req.live) ∧
    ∀ req ∈ requests, req.Guard row ∧ req.request.readFor row high = req.request.live

private theorem lower_exact (readings : List ThreeLines.Reading) (mixed : List FifthMixedInverse.Request)
    (requests : List Routed) (row : Row p) (high : Bool) :
    RoutedFits readings mixed requests row high ↔
      requests.all Routed.admits = true ∧
        FifthCenterInverse.Fits (readings ++ requests.flatMap Routed.probes)
          (mixed ++ requests.flatMap (Option.toList ∘ Routed.across))
          (requests.flatMap (Option.toList ∘ Routed.center)) row high true := by
  rw [FifthCenterInverse.fitsInferred_iff]
  constructor
  · rintro ⟨ordinary,old,validReads⟩
    have lower (q : Routed) (used : q ∈ requests) := (q.lower_exact row high).mp (validReads q used)
    refine ⟨List.all_eq_true.mpr (fun q used => (lower q used).1),?_,?_,?_⟩
    · intro probe used
      rcases List.mem_append.mp used with given | appended
      · exact ordinary probe given
      · obtain ⟨q,listed,inside⟩ := List.mem_flatMap.mp appended
        exact (lower q listed).2.1 probe inside
    · intro req used
      rcases List.mem_append.mp used with given | appended
      · exact old req given
      · obtain ⟨q,listed,inside⟩ := List.mem_flatMap.mp appended
        exact (lower q listed).2.2.1 req inside
    · intro req used
      obtain ⟨q,listed,inside⟩ := List.mem_flatMap.mp used
      exact (lower q listed).2.2.2 req inside
  · rintro ⟨valid,ordinary,mixedBits,centers⟩
    refine ⟨fun q used => ordinary q (List.mem_append.mpr (.inl used)),
      fun q used => mixedBits q (List.mem_append.mpr (.inl used)),?_⟩
    intro q used
    exact (q.lower_exact row high).mpr ⟨List.all_eq_true.mp valid q used,
      fun probe hit => ordinary probe (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨q,used,hit⟩))),
      fun req hit => mixedBits req (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨q,used,hit⟩))),
      fun req hit => centers req (List.mem_flatMap.mpr ⟨q,used,hit⟩)⟩

/-- Route certificates lower a batch to one invocation of the existing interval solver. -/
def solveRouted (p : Nat) (readings : List ThreeLines.Reading) (mixed : List FifthMixedInverse.Request)
    (requests : List Routed) : Option (List (Fin (p+1))) :=
  if requests.all Routed.admits then
    FifthCenterInverse.solveHolesByRanges p (readings ++ requests.flatMap Routed.probes)
      (mixed ++ requests.flatMap (Option.toList ∘ Routed.across))
      (requests.flatMap (Option.toList ∘ Routed.center)) true
  else none

theorem solveRouted_sound {p : Nat} {readings : List ThreeLines.Reading} {mixed : List FifthMixedInverse.Request}
    {requests : List Routed} {holes : List (Fin (p+1))} (hit : solveRouted p readings mixed requests = some holes)
    (high : Bool) :
    holes.Pairwise (fun a b => a.val < b.val) ∧ RoutedFits readings mixed requests (SparseRow.ofZeros p holes).alive high := by
  unfold solveRouted at hit
  split at hit
  · rename_i valid
    rw [FifthCenterInverse.solveHolesByRanges_exact _ _ _ _ true] at hit
    obtain ⟨sorted,fit⟩ := FifthCenterInverse.solveHoles_sound hit high
    exact ⟨sorted,(lower_exact _ _ _ _ high).mpr ⟨valid,fit⟩⟩
  · contradiction

theorem solveRouted_le (p : Nat) (readings : List ThreeLines.Reading) (mixed : List FifthMixedInverse.Request)
    (requests : List Routed) (row : Row p) (high : Bool) (fit : RoutedFits readings mixed requests row high) :
    ∃ holes, solveRouted p readings mixed requests = some holes ∧ holes.length ≤ FrontInverse.zeroCount row := by
  obtain ⟨valid,lower⟩ := (lower_exact _ _ _ _ high).mp fit
  rw [solveRouted,if_pos valid,FifthCenterInverse.solveHolesByRanges_exact _ _ _ _ true]
  exact FifthCenterInverse.solveHoles_le _ _ _ _ row high lower


private def routes : List Route := [.withinRun,.acrossFirst,.acrossSecond,.atThird]

private theorem mem_routes (route : Route) : route ∈ routes := by cases route <;> simp [routes]

private def select (first second : Option (List α)) : Option (List α) :=
  match first,second with
  | none,result | result,none => result
  | some a,some b => if a.length ≤ b.length then some a else some b

private theorem select_hit (a b : Option (List α)) (holes : List α)
    (hit : select a b = some holes) : a = some holes ∨ b = some holes := by
  cases a <;> cases b <;> simp [select] at hit ⊢ <;> try assumption
  split at hit
  · exact Or.inl (Option.some.inj hit)
  · exact Or.inr (Option.some.inj hit)

private theorem select_le (a b : Option (List α)) (holes : List α) (good : a = some holes ∨ b = some holes) :
    ∃ best, select a b = some best ∧ best.length ≤ holes.length := by
  rcases good with first | second
  · subst a
    cases b with
    | none => exact ⟨holes,rfl,Nat.le_refl _⟩
    | some earlier =>
      change ∃ best, (if holes.length ≤ earlier.length then some holes else some earlier) = some best ∧ _
      split
      · exact ⟨holes,rfl,Nat.le_refl _⟩
      · exact ⟨earlier,rfl,by omega⟩
  · subst b
    cases a with
    | none => exact ⟨holes,rfl,Nat.le_refl _⟩
    | some earlier =>
      change ∃ best, (if earlier.length ≤ holes.length then some earlier else some holes) = some best ∧ _
      split
      · exact ⟨earlier,rfl,by assumption⟩
      · exact ⟨holes,rfl,Nat.le_refl _⟩

private theorem foldSelect_hit (solve : Route → Option (List α)) (choices : List Route) (holes : List α)
    (hit : choices.foldr (fun route best => select (solve route) best) none = some holes) :
    ∃ route ∈ choices, solve route = some holes := by
  induction choices with
  | nil => contradiction
  | cons next rest ih =>
    rcases select_hit _ _ _ hit with found | later
    · exact ⟨next,List.mem_cons_self,found⟩
    · obtain ⟨route,used,found⟩ := ih later
      exact ⟨route,List.mem_cons_of_mem _ used,found⟩

private theorem foldSelect_le (solve : Route → Option (List α)) (choices : List Route)
    (route : Route) (used : route ∈ choices) (holes : List α) (hit : solve route = some holes) :
    ∃ best, choices.foldr (fun next best => select (solve next) best) none = some best ∧
      best.length ≤ holes.length := by
  induction choices with
  | nil => simp at used
  | cons next rest ih =>
    rcases List.mem_cons.mp used with rfl | later
    · exact select_le _ _ _ (.inl hit)
    · obtain ⟨first,found,le⟩ := ih later
      obtain ⟨best,chosen,smaller⟩ := select_le (solve next) _ _ (.inr found)
      exact ⟨best,chosen,Nat.le_trans smaller le⟩

/-- At most four branches for one question with an unknown route. All other
observations and routed requests are enforced together in each branch. -/
def solveOne (p : Nat) (readings : List ThreeLines.Reading) (mixed : List FifthMixedInverse.Request)
    (requests : List Routed) (q : Request) : Option (List (Fin (p+1))) :=
  routes.foldr (fun route best => select (solveRouted p readings mixed (⟨q,route⟩::requests)) best) none

def Fits (readings : List ThreeLines.Reading) (mixed : List FifthMixedInverse.Request)
    (requests : List Routed) (q : Request) (row : Row p) (high : Bool) : Prop :=
  RoutedFits readings mixed requests row high ∧
    row (residue p q.anchor) = false ∧ q.readFor row high = q.live

theorem solveOne_sound {p : Nat} {readings : List ThreeLines.Reading} {mixed : List FifthMixedInverse.Request}
    {requests : List Routed} {query : Request} {holes : List (Fin (p+1))}
    (hit : solveOne p readings mixed requests query = some holes) (high : Bool) :
    holes.Pairwise (fun a b => a.val < b.val) ∧ Fits readings mixed requests query (SparseRow.ofZeros p holes).alive high := by
  obtain ⟨route,_,branch⟩ := foldSelect_hit (fun route => solveRouted p readings mixed (⟨query,route⟩::requests)) _ _ hit
  obtain ⟨sorted,ordinary,oldMixed,readings⟩ := solveRouted_sound branch high
  have atQuery := readings ⟨query,route⟩ List.mem_cons_self
  exact ⟨sorted,⟨ordinary,oldMixed,fun r used => readings r (List.mem_cons_of_mem _ used)⟩,atQuery.1.1,atQuery.2⟩

theorem solveOne_le (p : Nat) (readings : List ThreeLines.Reading) (mixed : List FifthMixedInverse.Request)
    (requests : List Routed) (q : Request) (row : Row p) (high : Bool) (fit : Fits readings mixed requests q row high) :
    ∃ holes, solveOne p readings mixed requests q = some holes ∧ holes.length ≤ FrontInverse.zeroCount row := by
  obtain ⟨⟨ordinary,oldMixed,oldRequests⟩,dead,bit⟩ := fit
  obtain ⟨route,guard⟩ := some_route q row dead
  have uses : RoutedFits readings mixed (⟨q,route⟩::requests) row high := by
    refine ⟨ordinary,oldMixed,?_⟩
    intro r used
    rcases List.mem_cons.mp used with rfl | later
    · exact ⟨guard,bit⟩
    · exact oldRequests r later
  obtain ⟨branch,success,cost⟩ := solveRouted_le p readings mixed _ row high uses
  obtain ⟨holes,found,smaller⟩ := foldSelect_le
    (fun route => solveRouted p readings mixed (⟨q,route⟩::requests)) routes route (mem_routes route) branch success
  exact ⟨holes,found,Nat.le_trans smaller cost⟩

def compile (p : Nat) (origin : Int) (readings : List ThreeLines.Reading) (mixed : List FifthMixedInverse.Request)
    (requests : List Routed) (q : Request) : Option (FrontProgram p) :=
  (solveOne p readings mixed requests q).map fun holes => ⟨SparseRow.ofZeros p holes,origin,0⟩

theorem compile_complete (p : Nat) (origin : Int) (readings : List ThreeLines.Reading)
    (mixed : List FifthMixedInverse.Request) (requests : List Routed) (q : Request) (high : Bool) :
    (compile p origin readings mixed requests q).isSome = true ↔ ∃ row : Row p, Fits readings mixed requests q row high := by
  constructor
  · intro success
    obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp success
    obtain ⟨holes,chosen,_⟩ := Option.map_eq_some'.mp hit
    exact ⟨_,(solveOne_sound chosen high).2⟩
  · rintro ⟨row,fit⟩
    obtain ⟨holes,chosen,_⟩ := solveOne_le p readings mixed requests q row high fit
    simp [compile,chosen]

theorem compile_optimal {p : Nat} {origin : Int} {readings : List ThreeLines.Reading}
    {mixed : List FifthMixedInverse.Request} {requests : List Routed} {q : Request}
    {program : FrontProgram p} (hit : compile p origin readings mixed requests q = some program)
    (row : Row p) (high : Bool) (fit : Fits readings mixed requests q row high) :
    FrontInverse.zeroCount program.row.alive ≤ FrontInverse.zeroCount row := by
  obtain ⟨holes,chosen,rfl⟩ := Option.map_eq_some'.mp hit
  obtain ⟨other,found,bound⟩ := solveOne_le p readings mixed requests q row high fit
  rw [TrailColumns.zeroCount_exact holes (solveOne_sound chosen high).1,Option.some.inj (chosen.symm.trans found)]
  exact bound

theorem physical (q : Request) (row : Row p) (origin : Int) (high : Bool) :
    q.readFor row high = evolve (planarRule high) 8 (rowSeed origin (fun x => row (residue p x))) (q.site origin) := by
  cases upper : q.upper
  · simpa [Request.site,upper,Request.readFor,show origin-8+4 = origin-4 by omega] using
      fifth_exact _ (ruleChoice high) (fun x => row (residue p x)) origin 8 (q.anchor+3)
  · simpa [Request.site,upper,Request.readFor,show origin+8-4 = origin+4 by omega] using
      fifth_above _ (ruleChoice high) (fun x => row (residue p x)) origin 8 (q.anchor+3)

theorem compile_physical {p : Nat} {origin : Int} {readings : List ThreeLines.Reading}
    {mixed : List FifthMixedInverse.Request} {requests : List Routed} {q : Request}
    {program : FrontProgram p} (hit : compile p origin readings mixed requests q = some program) (high : Bool) :
    (∀ r ∈ readings, evolve (planarRule high) r.age program.initial (r.site origin) = r.live) ∧
    (∀ r ∈ mixed, program.row.alive (residue p r.anchor) = false ∧
      evolve (planarRule high) r.age program.initial (r.site origin) = r.live) ∧
    (∀ r ∈ requests, r.Guard program.row.alive ∧
      evolve (planarRule high) 8 program.initial (r.request.site origin) = r.request.live) ∧
    (program.row.alive (residue p q.anchor) = false ∧
      evolve (planarRule high) 8 program.initial (q.site origin) = q.live) := by
  obtain ⟨holes,chosen,rfl⟩ := Option.map_eq_some'.mp hit
  let row := (SparseRow.ofZeros p holes).alive
  have fit := (solveOne_sound chosen high).2
  refine ⟨?_,?_,?_,fit.2.1,?_⟩
  · intro read used
    rw [FrontProgram.initial,← read.readFor_physical _ (ruleChoice high),← read.rules_agree _ (ruleChoice high)]
    exact fit.1.1 read used
  · intro r used
    obtain ⟨dead,bit⟩ := fit.1.2.1 r used
    refine ⟨dead,?_⟩
    let seed := fun x => row (residue p x)
    change (fifthReplay (planarRule high) seed r.age).2 r.column = _ at bit
    cases upper : r.upper
    · rw [fifth_exact _ (ruleChoice high) seed origin r.age r.column] at bit
      simpa [FifthMixedInverse.Request.site,FifthMixedInverse.Request.column,FifthMixedInverse.Request.age,
        FifthMixedInterfaces.Observation.site,upper,FrontProgram.initial,row] using bit
    · rw [fifth_above _ (ruleChoice high) seed origin r.age r.column] at bit
      simpa [FifthMixedInverse.Request.site,FifthMixedInverse.Request.column,FifthMixedInverse.Request.age,
        FifthMixedInterfaces.Observation.site,upper,FrontProgram.initial,row] using bit
  · intro r used
    obtain ⟨guard,bit⟩ := fit.1.2.2 r used
    exact ⟨guard,(physical r.request row origin high).symm.trans bit⟩
  · exact (physical q row origin high).symm.trans fit.2.2

end CVLab.PeriodicColumns.FifthThird
