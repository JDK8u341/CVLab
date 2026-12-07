import CVLab.PeriodicUniformMacro
import CVLab.InteractionExamples

namespace CVLab.PeriodicColumns

/-- An xor of the current input with the input at a fixed distance. -/
def lifeBlockStride (stride : Nat) (row : Int → Bool) (j : Int) : Bool :=
  Bool.xor (row (j-stride)) (row j)

private theorem lifeBlockStride_double (stride : Nat) (row : Int → Bool) :
    lifeBlockStride stride (lifeBlockStride stride row) = lifeBlockStride (stride+stride) row := by
  funext j
  unfold lifeBlockStride
  rw [show j-(stride : Int)-stride = j-((stride+stride : Nat) : Int) by omega]
  generalize row (j-((stride+stride : Nat) : Int)) = a
  generalize row (j-stride) = b
  generalize row j = c
  revert a b c
  decide +kernel

private theorem iterate_double (f : α → α) (q : Nat) (x : α) :
    iterate f (2*q) x = iterate (fun a => f (f a)) q x := by
  induction q with
  | zero => rfl
  | succ q ih => rw [show 2*(q+1) = 2*q+1+1 by omega,iterate,iterate,ih,iterate]

/-- The q-th power factors into stride operators selected by the binary
digits of q. The closures built at each level share the smaller power. -/
def lifeBlockPower (q stride : Nat) (row : Int → Bool) : Int → Bool :=
  if q = 0 then row else
    let lower := lifeBlockPower (q/2) (stride+stride) row
    if q%2 = 1 then lifeBlockStride stride lower else lower
termination_by q
decreasing_by omega

theorem lifeBlockPower_exact (q stride : Nat) (row : Int → Bool) :
    lifeBlockPower q stride row = iterate (lifeBlockStride stride) q row := by
  induction q using Nat.strongRecOn generalizing stride with
  | ind q ih =>
    by_cases empty : q = 0
    · subst q
      rw [lifeBlockPower,if_pos rfl]
      rfl
    · rw [lifeBlockPower,if_neg empty]
      simp only [ih (q/2) (by omega)]
      have square : (fun a => lifeBlockStride stride (lifeBlockStride stride a)) =
          lifeBlockStride (stride+stride) := funext (lifeBlockStride_double stride)
      have combo := iterate_double (lifeBlockStride stride) (q/2) row
      rw [square] at combo
      rw [← combo]
      split
      · calc
          _ = iterate (lifeBlockStride stride) (2*(q/2)+1) row := rfl
          _ = _ := by congr 1; omega
      · congr 1
        omega

theorem lifeBlockPower_one_exact (q : Nat) (row : Int → Bool) :
    lifeBlockPower q 1 row = iterate (uniformBlockStep false) q row := by
  rw [lifeBlockPower_exact]
  rfl

theorem lifeBlockPower_add (q r : Nat) (row : Int → Bool) :
    lifeBlockPower r 1 (lifeBlockPower q 1 row) = lifeBlockPower (q+r) 1 row := by
  simp only [lifeBlockPower_exact,iterate_split]

/-- A power-of-two jump reduces to the displayed xor of two input readings. -/
theorem lifeBlockPower_two (k stride : Nat) (row : Int → Bool) :
    lifeBlockPower (2^k) stride row = lifeBlockStride (2^k*stride) row := by
  induction k generalizing stride with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul,lifeBlockPower_exact]
    rfl
  | succ k ih =>
    have factor : (2^(k+1) : Nat) = 2*2^k := by rw [Nat.pow_succ,Nat.mul_comm]
    have nonzero : (2^(k+1) : Nat) ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos _)
    rw [lifeBlockPower,if_neg nonzero]
    simp only [factor,show (2*2^k)/2 = 2^k by omega,show (2*2^k)%2 ≠ 1 by omega,if_false,ih]
    rw [Nat.mul_add,Nat.mul_assoc,Nat.two_mul]

private def blockMergeBit (high left right : Bool) : Bool :=
  if high then left || right else Bool.xor left right

/-- Combine two block inputs at the same addresses using the rule's
algebra. Each use of an input coordinate keeps the same Boolean value. -/
def uniformBlockMerge (high : Bool) (a b : Int → Bool) (j : Int) : Bool :=
  blockMergeBit high (a j) (b j)

theorem uniformBlockMerge_life (a b : Int → Bool) (j : Int) :
    uniformBlockMerge false a b j = Bool.xor (a j) (b j) := rfl

private theorem blockMerge_exchange (high a b c d : Bool) :
    blockMergeBit high (blockMergeBit high a b) (blockMergeBit high c d) =
      blockMergeBit high (blockMergeBit high a c) (blockMergeBit high b d) := by
  revert high a b c d
  decide +kernel

private theorem uniformBlockStep_merge (high : Bool) (a b : Int → Bool) :
    uniformBlockStep high (uniformBlockMerge high a b) =
      uniformBlockMerge high (uniformBlockStep high a) (uniformBlockStep high b) := by
  funext j
  simpa only [uniformBlockMerge,uniformBlockStep,blockMergeBit] using
    blockMerge_exchange high (a (j-1)) (b (j-1)) (a j) (b j)

/-- Evolve a merged pair or merge its two evolved values. Both readings
are identical for arbitrary inputs and any block clock. -/
theorem uniformBlockEvolution_merge (high : Bool) (q : Nat) (a b : Int → Bool) :
    iterate (uniformBlockStep high) q (uniformBlockMerge high a b) =
      uniformBlockMerge high (iterate (uniformBlockStep high) q a) (iterate (uniformBlockStep high) q b) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [iterate,ih,uniformBlockStep_merge]
    rfl

theorem lifeBlockPower_merge (q : Nat) (a b : Int → Bool) :
    lifeBlockPower q 1 (uniformBlockMerge false a b) =
      uniformBlockMerge false (lifeBlockPower q 1 a) (lifeBlockPower q 1 b) := by
  simp only [lifeBlockPower_one_exact,uniformBlockEvolution_merge]

/-- The high rule expands a block interval by one on the right each round. -/
theorem highBlockInterval_exact (lo hi : Int) (size : lo ≤ hi) (q : Nat) :
    iterate (uniformBlockStep true) q (liveInterval lo hi) = liveInterval lo (hi+q) := by
  induction q with
  | zero => simp [iterate]
  | succ n ih =>
    rw [iterate,ih]
    funext j
    apply Bool.eq_iff_iff.mpr
    simp only [uniformBlockStep,liveInterval,if_true,Bool.or_eq_true,decide_eq_true_eq,Int.natCast_succ]
    omega

/-- A HighLife band with a consecutive interval of initially live
blocks has an endpoint-only reader at every physical age. -/
def readHighBlockInterval (lo hi : Int) (t : Nat) (site : Point) : Bool :=
  uniformBlockPlane t (t%2 == 1) (liveInterval lo (hi+(t/2 : Nat))) site

theorem readHighBlockInterval_planar (lo hi : Int) (size : lo ≤ hi) (t : Nat) (site : Point) :
    readHighBlockInterval lo hi t site =
      evolve highLife t (uniformBlockPlane 0 false (liveInterval lo hi)) site := by
  change _ = evolve (planarRule true) t (uniformBlockPlane 0 false (liveInterval lo hi)) site
  rw [uniformBlockPlane_evolve,highBlockInterval_exact lo hi size]
  rfl

theorem lifeBlockPower_planar (row : Int → Bool) (t : Nat) :
    uniformBlockPlane t (t%2 == 1) (lifeBlockPower (t/2) 1 row) =
      evolve life t (uniformBlockPlane 0 false row) := by
  change _ = evolve (planarRule false) t _
  rw [lifeBlockPower_one_exact,uniformBlockPlane_evolve]

private theorem blockStep_shift (high : Bool) (a : Int) (row : Int → Bool) :
    uniformBlockStep high (fun j => row (j-a)) = fun j => uniformBlockStep high row (j-a) := by
  funext j
  unfold uniformBlockStep
  dsimp only
  rw [show j-1-a = j-a-1 by omega]

theorem uniformBlockEvolution_shift (high : Bool) (a : Int) (row : Int → Bool) (q : Nat) :
    iterate (uniformBlockStep high) q (fun j => row (j-a)) =
      fun j => iterate (uniformBlockStep high) q row (j-a) := by
  induction q with
  | zero => rfl
  | succ n ih => rw [iterate,ih,blockStep_shift,iterate]

private theorem lifeBlock_blank (q : Nat) :
    iterate (uniformBlockStep false) q (fun _ => false) = fun _ => false := by
  induction q with
  | zero => rfl
  | succ n ih =>
    rw [iterate,ih]
    rfl

/-- Every submask selects an input that changes the answer when flipped
from the all-zero input. -/
theorem lifeBlockImpulse_changes (q k : Nat) (submask : k &&& q = k) (j : Int) :
    lifeBlockPower q 1 (fun _ => false) j = false ∧
    lifeBlockPower q 1 (fun x => uniformBlockImpulse (x-(j-k))) j = true := by
  rw [lifeBlockPower_one_exact,lifeBlockPower_one_exact,lifeBlock_blank,uniformBlockEvolution_shift,← readLifeBlock_exact]
  constructor
  · rfl
  · have atK : j-(j-(k : Int)) = k := by omega
    change readLifeBlock q (j-(j-(k : Int))) = true
    rw [atK]
    simp [readLifeBlock,submask]

/-- A finite adaptive algorithm that acquires its block values one
coordinate at a time. The two edges keep the queried identity explicit. -/
inductive BlockQuery where
  | output (value : Bool)
  | ask (position : Int) (dead live : BlockQuery)

def BlockQuery.run (input : Int → Bool) : BlockQuery → Bool
  | .output value => value
  | .ask x dead live => if input x then run input live else run input dead

def BlockQuery.deadTrace : BlockQuery → List Int
  | .output _ => []
  | .ask x dead _ => x :: dead.deadTrace

theorem BlockQuery.deadTrace_sound (query : BlockQuery) (input : Int → Bool)
    (matchDead : ∀ x ∈ query.deadTrace, input x = false) :
    query.run input = query.run (fun _ => false) := by
  induction query with
  | output bit => rfl
  | ask x dead live ih _ =>
    have bit := matchDead x (by simp [deadTrace])
    simp only [run,bit,Bool.false_eq_true,if_false]
    exact ih (fun y member => matchDead y (List.mem_cons_of_mem _ member))

theorem BlockQuery.life_needs_submask (query : BlockQuery) (q : Nat) (j : Int)
    (correct : ∀ row, query.run row = lifeBlockPower q 1 row j) (k : Nat) (submask : k &&& q = k) :
    j-(k : Int) ∈ query.deadTrace := by
  by_cases queried : j-(k : Int) ∈ query.deadTrace
  · exact queried
  · let input := fun x => uniformBlockImpulse (x-(j-(k : Int)))
    have clear (x : Int) (member : x ∈ query.deadTrace) : input x = false := by
      unfold input uniformBlockImpulse
      apply beq_eq_false_iff_ne.mpr
      intro same
      exact queried ((show x = j-(k : Int) by omega) ▸ member)
    have same := query.deadTrace_sound input clear
    rw [correct input,correct (fun _ => false)] at same
    have changes := lifeBlockImpulse_changes q k submask j
    rw [changes.1,changes.2] at same
    contradiction

/-- Agreement at the submask offsets suffices for an exact Life
read. Each recursive call shifts the original input identities. -/
theorem lifeBlockPower_congr (q stride : Nat) (row other : Int → Bool) (j : Int)
    (agree : ∀ k : Nat, k &&& q = k →
      row (j-((stride*k : Nat) : Int)) = other (j-((stride*k : Nat) : Int))) :
    lifeBlockPower q stride row j = lifeBlockPower q stride other j := by
  induction q using Nat.strongRecOn generalizing stride j with
  | ind q ih =>
    by_cases empty : q = 0
    · subst q
      have reduced (input : Int → Bool) : lifeBlockPower 0 stride input = input := by
        rw [lifeBlockPower,if_pos rfl]
      rw [reduced row,reduced other]
      simpa only [Nat.mul_zero,Int.ofNat_zero,Int.sub_zero] using agree 0 (by decide)
    · let half := q/2
      have unroll (input : Int → Bool) : lifeBlockPower q stride input =
          if q%2 = 1 then lifeBlockStride stride (lifeBlockPower half (stride+stride) input)
          else lifeBlockPower half (stride+stride) input := by
        rw [lifeBlockPower,if_neg empty]
      rw [unroll row,unroll other]
      let low := q%2
      have limit : low < 2 := Nat.mod_lt _ (by decide)
      have clock : 2*half+low = q := by dsimp [half,low]; omega
      have offset (k b : Nat) (submask : k &&& half = k) (chosen : b%2 = 0 ∨ low = 1)
          (digit : b < 2) : (2*k+b) &&& q = 2*k+b := by
        rw [← clock]
        apply (submask_double half (2*k+b) low limit).mpr
        refine ⟨?_,?_⟩
        · simpa only [show (2*k+b)%2 = b%2 by omega] using chosen
        · simpa only [show (2*k+b)/2 = k by omega] using submask
      have plain (k : Nat) :
          j-(((stride+stride)*k : Nat) : Int) = j-((stride*(2*k) : Nat) : Int) := by
        rw [← Nat.mul_assoc,Nat.mul_two]
      have shifted (k : Nat) :
          j-(stride : Int)-(((stride+stride)*k : Nat) : Int) = j-((stride*(2*k+1) : Nat) : Int) := by
        rw [Nat.mul_add,Nat.mul_one,Int.natCast_add,← Nat.mul_assoc,Nat.mul_two]
        omega
      have right : lifeBlockPower half (stride+stride) row j =
          lifeBlockPower half (stride+stride) other j := by
        apply ih half (by dsimp [half]; omega)
        intro k submask
        rw [plain k]
        exact agree (2*k) (by simpa only [Nat.add_zero] using offset k 0 submask (.inl rfl) (by decide))
      by_cases active : q%2 = 1
      · simp only [if_pos active,lifeBlockStride]
        have left : lifeBlockPower half (stride+stride) row (j-stride) =
            lifeBlockPower half (stride+stride) other (j-stride) := by
          apply ih half (by dsimp [half]; omega)
          intro k submask
          rw [shifted k]
          exact agree (2*k+1) (offset k 1 submask (.inr active) (by decide))
        rw [left,right]
      · simpa only [if_neg active] using right

/-- At an all-one time mask, every offset in the contiguous backward
range must be read on the all-zero input, even with adaptive branching. -/
theorem BlockQuery.life_deadTrace_lower (query : BlockQuery) (width : Nat) (j : Int)
    (correct : ∀ row, query.run row = lifeBlockPower (2^width-1) 1 row j) :
    2^width ≤ query.deadTrace.length := by
  let coords := (List.finRange (2^width)).map (fun k => j-(k.val : Int))
  have distinct : coords.Nodup := by
    apply List.pairwise_map.mpr
    apply (finRange_distinct _).imp
    intro a b ne same
    apply ne
    exact Fin.ext (by omega)
  have included (x : Int) (member : x ∈ coords) : x ∈ query.deadTrace := by
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp member
    exact query.life_needs_submask _ _ correct k.val (Nat.and_two_pow_sub_one_of_lt_two_pow k.isLt)
  have bound := nodup_length_of_subset coords query.deadTrace distinct included
  simpa only [coords,List.length_map,List.length_finRange] using bound

end CVLab.PeriodicColumns
