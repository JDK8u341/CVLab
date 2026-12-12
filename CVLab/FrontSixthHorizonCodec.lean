import CVLab.FrontSixthAgeSupplement
import CVLab.FrontSixthHorizonAnalyze
import CVLab.FrontSixthHorizonReplay

namespace CVLab.FrontSixth.History.ActionRank.Horizon

open FrontFifth.History.ShortTail (Profile)
open AgeTransfer (liveLength_final)

/-- The same field serves all ages t through u and both rules.
    The old action and the common physical span are side information. -/
def budget (t u : Nat) := 14*(u-t)+120

/-- For reset actions every observation clamps the offset at 15.
    Smaller leading lengths collapse at the start, larger ones at the end. -/
def bucket (t u m : Nat) := min (2*(u-t)+15) (m-(2*t-16))

/-- Bucket zero uses a short representative with at least seven cells
    following the preceding dead cell. No extra padding is required. -/
def representative (t h b : Nat) :=
  if b = 0 then 6-h else 2*t-16+b

theorem bucket_exact (early : 60 ≤ t) (lo : t ≤ v) (hi : v ≤ u) (h m : Nat) :
    min 15 (2*v-1-representative t h (bucket t u m)) = min 15 (2*v-1-m) := by
  unfold representative bucket
  split <;> omega

def Form.reduce (t u : Nat) : Form → Form
  | .run n => .run (min (2*u) n)
  | .tip m s => .tip m s
  | .reset m s => .reset (representative t s.1.val (bucket t u m)) s

theorem Form.reduce_valid (early : 60 ≤ t) (later : t ≤ u) (f : Form) (ok : f.Valid width) :
    (f.reduce t u).Valid width := by
  cases f with
  | run n =>
    simp only [Valid,reduce] at ok ⊢
    omega
  | tip => exact ok
  | reset m s =>
    have := s.1.isLt
    simp only [Valid,reduce,representative,bucket] at ok ⊢
    split <;> omega

theorem Form.reduce_effect (q : BlockProgram rule v) (late : 60 ≤ v)
    (early : 60 ≤ t) (lo : t ≤ v) (hi : v ≤ u) (f : Form) (ok : f.Valid width)
    (code : CompactCode rule v) :
    (f.reduce t u).effect q late width code = f.effect q late width code := by
  cases f with
  | run n =>
    by_cases fits : n ≤ 2*u
    · rw [reduce,Nat.min_eq_right fits]
    simp only [Valid] at ok
    rw [reduce,Nat.min_eq_left (by omega : 2*u ≤ n),effect,if_neg (by omega),effect]
    split
    · rw [q.full_live_constant late n (by omega)]
      exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
  | tip => rfl
  | reset m s =>
    rw [reduce,effect,effect,output_cap _ _ _ (bucket_exact early lo hi s.1.val m)]

/-- The tag uses one value for short live words, seven for open tips,
    and seven per reset bucket. Long runs reuse the same alphabet. -/
def Form.tag (t u : Nat) : Form → Fin (budget t u)
  | .run n => ⟨min (2*(u-t)) (n-2*t),by unfold budget; omega⟩
  | .tip _ s => ⟨1+s.1.val,by unfold budget; have := s.1.isLt; omega⟩
  | .reset m s => ⟨8+7*bucket t u m+s.1.val,by
      have := s.1.isLt
      unfold bucket budget
      omega⟩

private def atShape (h k : Nat) : Profile :=
  ⟨⟨min h 6,by omega⟩,⟨min k (min h 6),Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩⟩

private theorem atShape_exact (s : Profile) : atShape s.1.val s.2.val = s := by
  obtain ⟨⟨h,small⟩,⟨k,bound⟩⟩ := s
  change k < h+1 at bound
  have eh : min h 6 = h := Nat.min_eq_left (by omega)
  have ek : min k (min h 6) = k := Nat.min_eq_left (by omega)
  apply Sigma.ext (Fin.ext eh)
  have finEq {n m : Nat} (len : n = m) (a : Fin n) (b : Fin m) (val : a.val = b.val) : HEq a b := by
    subst m
    exact heq_of_eq (Fin.ext val)
  exact finEq (congrArg (·+1) eh) _ _ ek

/-- Deterministic even on unused symbols. Correctness concerns tags
    and counts supplied by the same physical input. -/
def unpack (t u width n : Nat) (tag : Fin (budget t u)) : Form :=
  if 7 ≤ n then .run (n+tag.val)
  else if tag.val = 0 then .run n
  else if tag.val < 8 then .tip (width-tag.val) (atShape (tag.val-1) n)
  else
    let h := (tag.val-8)%7
    let b := (tag.val-8)/7
    .reset (representative t h b) (atShape h n)

theorem unpack_tag (early : 60 ≤ t) (later : t ≤ u) (f : Form) (ok : f.Valid width) :
    unpack t u width (min (2*t) f.last) (f.tag t u) = f.reduce t u := by
  cases f with
  | run n =>
    simp only [Form.tag,unpack,Form.last,Form.reduce]
    by_cases long : 7 ≤ n
    · rw [if_pos (by omega)]
      congr 1
      omega
    · rw [if_neg (by omega),if_pos (by omega)]
      congr 1
      omega
  | tip m s =>
    have := s.1.isLt
    have := s.2.isLt
    change m+1+s.1.val = width at ok
    simp only [Form.tag,unpack,Form.last,Form.reduce]
    rw [Nat.min_eq_right (by omega : s.2.val ≤ 2*t),if_neg (by omega),if_neg (by omega),
      if_pos (by omega),show width-(1+s.1.val) = m by omega,Nat.add_sub_cancel_left,atShape_exact]
  | reset m s =>
    have := s.1.isLt
    have := s.2.isLt
    simp only [Form.tag,unpack,Form.last,Form.reduce]
    rw [Nat.min_eq_right (by omega : s.2.val ≤ 2*t),if_neg (by omega),if_neg (by omega),
      if_neg (by omega)]
    rw [show (8+7*bucket t u m+s.1.val-8)%7 = s.1.val by omega,
      show (8+7*bucket t u m+s.1.val-8)/7 = bucket t u m by omega,atShape_exact]

/-- No phase table, target age loop, or target history code is used
    during construction. -/
def store (t u : Nat) (input : Input) : Fin (budget t u) := (analyze input).tag t u

variable {p : BlockProgram high t} {early : 60 ≤ t}
  {q : BlockProgram rule v} {late : 60 ≤ v}

def load (before : Directory p early) (u : Nat) (old : Fin (count p early))
    (width : Nat) (tag : Fin (budget t u)) : Form :=
  unpack t u width (p.liveLength early (before.get old).run) tag

def recover (before : Directory p early) (after : Directory q late) (u : Nat)
    (old : Fin (count p early)) (width : Nat) (tag : Fin (budget t u)) : Fin (count q late) :=
  (load before u old width tag).rank after width

theorem load_exact (before : Directory p early) (later : t ≤ u) (input : Input) :
    load before u (before.encode input) (FrontStream.span input) (store t u input) =
      (analyze input).reduce t u := by
  rw [load,liveLength_final,← analyze_last,store,unpack_tag early later _ (analyze_valid input)]

theorem recover_exact (before : Directory p early) (after : Directory q late)
    (lo : t ≤ v) (hi : v ≤ u) (input : Input) :
    recover before after u (before.encode input) (FrontStream.span input) (store t u input) =
      after.encode input := by
  rw [recover,load_exact before (Nat.le_trans lo hi)]
  apply after.extensional
  intro code
  rw [Form.rank_effect,after.encode_exact,
    Form.reduce_effect q late early lo hi _ (analyze_valid input)]
  exact (analyze_spec q late input).2.2 code

theorem correct (before : Directory p early) (after : Directory q late)
    (lo : t ≤ v) (hi : v ≤ u) :
    AgeTransfer.Universal.Reads before rule v (store t u)
      (fun old width tag => after.decode (recover before after u old width tag)) := by
  intro input past future offset
  dsimp only
  rw [recover_exact before after lo hi]
  exact after.correct input past future offset

end CVLab.FrontSixth.History.ActionRank.Horizon
