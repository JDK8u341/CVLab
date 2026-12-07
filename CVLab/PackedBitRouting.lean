import CVLab.FiniteBoard

namespace CVLab.PackedBitRouting

/-- The source of one bit in a newly wired word. -/
inductive Source where
  | fixed (value : Bool)
  | held (index : Nat)
  | added (index : Nat)

def Source.read (held added : Nat) : Source → Bool
  | .fixed bit => bit
  | .held index => held.testBit index
  | .added index => added.testBit index

abbrev Wire (width : Nat) := Nat × Fin (2^width)

private def orBits (a b : Fin (2^width)) : Fin (2^width) :=
  ⟨a.val ||| b.val, by
    apply Nat.lt_pow_two_of_testBit
    intro i outside
    have enough := Nat.pow_le_pow_right Nat.zero_lt_two outside
    rw [Nat.testBit_or,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.isLt enough),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt enough)]
    rfl⟩

private def wireList (choose : Fin width → Option Nat) : List (Wire width) :=
  (List.finRange width).filterMap fun dest => (choose dest).map fun src =>
    (src,⟨2^dest.val,Nat.pow_lt_pow_of_lt (by decide) dest.isLt⟩)

private def applyWires (wires : List (Wire width)) (bits : Nat) : Fin (2^width) :=
  wires.foldr (fun wire acc =>
    if bits.testBit wire.1 then orBits wire.2 acc else acc) ⟨0,Nat.two_pow_pos _⟩

private theorem applyWires_bit (wires : List (Wire width)) (bits i : Nat) :
    (applyWires wires bits).val.testBit i = true ↔
      ∃ w ∈ wires, bits.testBit w.1 = true ∧ w.2.val.testBit i = true := by
  induction wires with
  | nil => simp [applyWires]
  | cons wire rest ih =>
    by_cases enabled : bits.testBit wire.1 = true
    · simp only [applyWires,List.foldr_cons,if_pos enabled,orBits,Nat.testBit_or,Bool.or_eq_true]
      change (wire.2.val.testBit i = true ∨ (applyWires rest bits).val.testBit i = true) ↔ _
      simp only [ih,List.mem_cons]
      constructor
      · rintro (head | ⟨w,found,a,b⟩)
        · exact ⟨wire,.inl rfl,enabled,head⟩
        · exact ⟨w,.inr found,a,b⟩
      · rintro ⟨w,rfl | found,a,b⟩
        · exact .inl b
        · exact .inr ⟨w,found,a,b⟩
    · change ((if bits.testBit wire.1 then _ else applyWires rest bits).val.testBit i = true) ↔ _
      rw [if_neg enabled,ih]
      constructor
      · rintro ⟨w,found,a,b⟩
        exact ⟨w,List.mem_cons_of_mem _ found,a,b⟩
      · rintro ⟨w,found,a,b⟩
        rcases List.mem_cons.mp found with rfl | listed
        · exact (enabled a).elim
        · exact ⟨w,listed,a,b⟩

private theorem wired_bit (choose : Fin width → Option Nat) (word : Nat) (i : Fin width) :
    (applyWires (wireList choose) word).val.testBit i.val = (choose i).any word.testBit := by
  apply Bool.eq_iff_iff.mpr
  rw [applyWires_bit]
  constructor
  · rintro ⟨wire,listed,enabled,set⟩
    obtain ⟨j,_,found⟩ := List.mem_filterMap.mp listed
    cases source : choose j with
    | none => simp [source] at found
    | some src =>
      have eq : (src, (⟨2^j.val,Nat.pow_lt_pow_of_lt (by decide) j.isLt⟩ : Fin (2^width))) = wire := by
        simpa only [source,Option.map_some',Option.some.injEq] using found
      subst wire
      have same : j = i := Fin.ext (by simpa [Nat.testBit_two_pow] using set)
      subst j
      simp [source,enabled]
  · cases source : choose i with
    | none => simp
    | some src =>
      intro enabled
      refine ⟨(src,⟨2^i.val,Nat.pow_lt_pow_of_lt (by decide) i.isLt⟩),?_,?_,by simp [Nat.testBit_two_pow]⟩
      · exact List.mem_filterMap.mpr ⟨i,mem_finRange _,by simp [source]⟩
      · simpa using enabled

structure Plan (width : Nat) where
  static : Fin (2^width)
  held : List (Wire width)
  added : List (Wire width)

def plan (layout : Fin width → Source) : Plan width :=
  let slots := Vector.ofFn layout
  let source (i : Fin width) := slots[i.val]
  let constant i := match source i with | .fixed bit => bit | _ => false
  let readConstant i := if valid : i < width then constant ⟨i,valid⟩ else false
  ⟨⟨packBits readConstant 0 width,packBits_bound _ _⟩,
    wireList (fun i => match source i with | .held atBit => some atBit | _ => none),
    wireList (fun i => match source i with | .added atBit => some atBit | _ => none)⟩

/-- Computed once per incoming key. -/
def Plan.base (p : Plan width) (held : Nat) : Fin (2^width) := orBits p.static (applyWires p.held held)

/-- Only the routes fed by fresh bits are applied for each candidate. -/
def Plan.extend (p : Plan width) (base : Fin (2^width)) (added : Nat) : Fin (2^width) :=
  orBits base (applyWires p.added added)

theorem plan_bit (layout : Fin width → Source) (held added : Nat) (i : Fin width) :
    ((plan layout).extend ((plan layout).base held) added).val.testBit i.val =
      (layout i).read held added := by
  simp only [Plan.extend,Plan.base,orBits,Nat.testBit_or,plan,testBit_packBits,Nat.zero_le,Nat.zero_add,
    true_and,i.isLt,if_true,dif_pos,wired_bit,Vector.getElem_ofFn]
  cases layout i <;> simp [Source.read]

end CVLab.PackedBitRouting
