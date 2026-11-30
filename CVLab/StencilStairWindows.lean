import CVLab.StencilStairChart

namespace CVLab.StencilCompletion

private theorem timedCode_shift_at (high : Bool) (t : Nat) (center displacement : Point) (seed : Config) :
    timedCode high t center (shift displacement seed) = timedCode high t (sub center displacement) seed := by
  unfold timedCode
  rw [evolve_shift]
  apply congrArg (representative high)
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases small : i < 9
  · rw [readMask_bit _ _ ⟨i,small⟩,readMask_bit _ _ ⟨i,small⟩]
    exact congrArg (evolve (rule high) t seed) (sub_add_eq_add_sub center _ displacement)
  · rw [mask_bit_outside _ (by omega : 9 ≤ i),mask_bit_outside _ (by omega : 9 ≤ i)]

private def columnSites (origin : Point) : List StripGap → List Point
  | [] => [(origin.1,origin.2+2)]
  | gap::rest => (origin.1,origin.2+2)::columnSites (origin.1,origin.2+(gap.distance : Int)) rest

private theorem column_reads (high : Bool) (seed : Config) (origin : Point) (gaps : List StripGap) :
    planeGapChain high (shift (-origin.1,0) seed) gaps origin.2 =
      (columnSites origin gaps).all (fun point => timedCode high 1 point seed == 258) := by
  have translate (x y : Int) :
      timedCode high 1 (0,y) (shift (-x,0) seed) = timedCode high 1 (x,y) seed := by
    rw [timedCode_shift_at]
    congr 1
    apply Prod.ext <;> simp only [sub,Prod.fst,Prod.snd] <;> omega
  induction gaps generalizing origin with
  | nil => simp only [planeGapChain,columnSites,List.all_cons,List.all_nil,Bool.and_true,translate]
  | cons gap tail ih =>
    simp only [planeGapChain,columnSites,List.all_cons,translate]
    exact congrArg (fun rest => (timedCode high 1 (origin.1,origin.2+2) seed == 258) && rest)
      (ih (origin.1,origin.2+(gap.distance : Int)))

private theorem column_regions (origin p : Point) (gaps : List StripGap) :
    (origin.1-2 ≤ p.1 ∧ p.1 ≤ origin.1+2 ∧ origin.2 ≤ p.2 ∧
      p.2 < origin.2+(↑((gaps.map StripGap.distance).sum+5) : Int)) ↔
      ∃ site ∈ columnSites origin gaps, within 2 site p := by
  induction gaps generalizing origin with
  | nil =>
    simp only [columnSites,List.mem_singleton,exists_eq_left,List.map_nil,List.sum_nil,Nat.zero_add]
    change _ ↔ origin.1-2 ≤ p.1 ∧ p.1 ≤ origin.1+2 ∧ origin.2+2-2 ≤ p.2 ∧ p.2 ≤ origin.2+2+2
    omega
  | cons gap tail ih =>
    have near : gap.distance ≤ 5 := by cases gap <;> decide
    have far : 3 ≤ gap.distance := by cases gap <;> decide
    let next : Point := (origin.1,origin.2+(gap.distance : Int))
    have span : (↑(((gap::tail).map StripGap.distance).sum+5) : Int) =
        (gap.distance : Int)+↑((tail.map StripGap.distance).sum+5) := by
      simp only [List.map_cons,List.sum_cons,Int.natCast_add]
      omega
    rw [span]
    constructor
    · rintro ⟨left,right,lower,upper⟩
      by_cases first : p.2 < origin.2+5
      · refine ⟨(origin.1,origin.2+2),List.mem_cons_self,?_⟩
        change origin.1-2 ≤ p.1 ∧ p.1 ≤ origin.1+2 ∧ origin.2+2-2 ≤ p.2 ∧ p.2 ≤ origin.2+2+2
        omega
      · have inTail : next.1-2 ≤ p.1 ∧ p.1 ≤ next.1+2 ∧ next.2 ≤ p.2 ∧
            p.2 < next.2+(↑((tail.map StripGap.distance).sum+5) : Int) := by
          simp only [next,Prod.fst,Prod.snd]
          omega
        obtain ⟨site,member,close⟩ := (ih next).mp inTail
        exact ⟨site,List.mem_cons_of_mem _ member,close⟩
    · rintro ⟨site,member,close⟩
      rcases List.mem_cons.mp member with atFirst | later
      · subst site
        change origin.1-2 ≤ p.1 ∧ p.1 ≤ origin.1+2 ∧ origin.2+2-2 ≤ p.2 ∧ p.2 ≤ origin.2+2+2 at close
        omega
      · have inTail := (ih next).mpr ⟨site,later,close⟩
        simp only [next,Prod.fst,Prod.snd] at inTail
        omega

namespace StairStack

def windows : StairStack → Point → List Point
  | .band block, origin => columnSites origin block.gaps
  | .join east low upper, origin => windows low origin ++ windows upper (upperOrigin origin low east)

theorem planeReadout_windows (high : Bool) (stack : StairStack) (origin : Point) (seed : Config) :
    stack.planeReadout high seed origin =
      (stack.windows origin).all (fun site => timedCode high 1 site seed == 258) := by
  induction stack generalizing origin with
  | band block =>
    change block.planeReadout high (shift (-origin.1,0) seed) origin.2 = _
    rw [MixedStack.planeReadout_gaps]
    exact column_reads high seed origin block.gaps
  | join east low upper lo hi => simp only [planeReadout,windows,List.all_append,lo,hi]

/-- The chart uses exactly the union of the windows' radius-two input
    squares, including their common cells on a shifted hinge row. -/
theorem region_windows (stack : StairStack) (origin p : Point) :
    stack.region origin p ↔ ∃ site ∈ stack.windows origin, within 2 site p := by
  induction stack generalizing origin with
  | band block =>
    change bandRegion block origin p ↔ ∃ site ∈ columnSites origin block.gaps, within 2 site p
    simp only [bandRegion,block.height_of_gaps]
    exact column_regions origin p block.gaps
  | join east low upper lo hi =>
    simp only [region,windows,lo,hi,List.mem_append]
    constructor
    · rintro (⟨site,mem,good⟩ | ⟨site,mem,good⟩)
      · exact ⟨site,Or.inl mem,good⟩
      · exact ⟨site,Or.inr mem,good⟩
    · rintro ⟨site,inside,close⟩
      exact inside.elim (fun h => Or.inl ⟨site,h,close⟩) (fun h => Or.inr ⟨site,h,close⟩)

theorem readout_windows (high : Bool) (stack : StairStack) (origin : Point) (seed : Config) :
    stack.readout high (stack.capture origin seed) =
      (stack.windows origin).all (fun site => timedCode high 1 site seed == 258) := by
  rw [readout_capture,planeReadout_windows]

theorem capture_eq_on_region (stack : StairStack) (origin : Point) (seed next : Config)
    (agree : ∀ p, stack.region origin p → seed p = next p) :
    stack.capture origin seed = stack.capture origin next := by
  apply stack.place_region_inj origin
  intro p inside
  rw [stack.place_capture origin seed p inside,stack.place_capture origin next p inside]
  exact agree p inside

/-- Two trees listing the same physical windows can exchange their
    canonical packed assignments without retaining exterior cells. -/
def rechart (first second : StairStack) (origin : Point) (bits : BitVec first.width) : BitVec second.width :=
  second.capture origin (first.place origin bits)

theorem rechart_reads (high : Bool) (first second : StairStack) (origin : Point)
    (same : first.windows origin = second.windows origin) (bits : BitVec first.width) :
    second.readout high (rechart first second origin bits) = first.readout high bits := by
  rw [rechart,readout_windows,← same,← planeReadout_windows,← readout_place]

theorem rechart_comp (first second third : StairStack) (origin : Point)
    (same : second.windows origin = third.windows origin) (bits : BitVec first.width) :
    rechart second third origin (rechart first second origin bits) = rechart first third origin bits := by
  unfold rechart
  apply third.capture_eq_on_region origin
  intro p inside
  have belongs : second.region origin p := by
    rw [region_windows,same,← region_windows]
    exact inside
  exact second.place_capture origin _ p belongs

theorem rechart_inverse (first second : StairStack) (origin : Point)
    (same : first.windows origin = second.windows origin) (bits : BitVec first.width) :
    rechart second first origin (rechart first second origin bits) = bits := by
  rw [rechart_comp first second first origin same.symm,rechart,capture_place]

/-- Reassociating three shifted bands preserves actual observation sites. -/
theorem join_assoc_windows (a b c : StairStack) (first next : Nat) (origin : Point) :
    ((a.join first b).join next c).windows origin =
      (a.join first (b.join next c)).windows origin := by
  have tall := b.height_ge
  have origins : upperOrigin origin (a.join first b) next =
      upperOrigin (upperOrigin origin a first) b next := by
    apply Prod.ext <;> simp only [upperOrigin,height,drift,Prod.fst,Prod.snd,Int.natCast_add] <;> omega
  simp only [windows,origins,List.append_assoc]

theorem affineWidth_windows (high : Bool) (stack : StairStack) (origin : Point) (summary : Nat) :
    (∃ encode : BitVec stack.width → BitVec summary, ∃ decode : BitVec summary → Bool,
      (∀ a b, encode (a ^^^ b) = encode a ^^^ encode b ^^^ encode 0) ∧
      (∀ input, decode (encode input) =
        (stack.windows origin).all (fun site => timedCode high 1 site (stack.place origin input) == 258))) ↔
      stack.width ≤ summary := by
  simpa only [planeReadout_windows] using affineWidth_plane high stack origin summary

end StairStack
end CVLab.StencilCompletion
