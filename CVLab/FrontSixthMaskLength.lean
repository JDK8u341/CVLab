import CVLab.FrontSixthMaskCodes

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.MaskLength

open ContiguousSeam.CountTransfer (Transfer Pair)

/-- Extend each reachable state by either choice of the next window.
    Deduplicate before proceeding to the following layer. -/
private def next (xs : List (Fin 40)) : List (Fin 40) :=
  (xs.flatMap fun i => [MaskCode.step i false,MaskCode.step i true]).eraseDups

private theorem mem_next (xs : List (Fin 40)) (i : Fin 40) :
    i ∈ next xs ↔ ∃ j ∈ xs, ∃ bit, MaskCode.step j bit = i := by
  simp only [next,List.eraseDups,eraseDupsLoop_member,List.not_mem_nil,or_false,
    List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨j,h,eq|eq⟩
    · exact ⟨j,h,false,eq.symm⟩
    · exact ⟨j,h,true,eq.symm⟩
  · rintro ⟨j,h,_|_,eq⟩
    · exact ⟨j,h,.inl eq.symm⟩
    · exact ⟨j,h,.inr eq.symm⟩

private def layer : Nat → List (Fin 40)
  | 0 => [MaskCode.start]
  | n+1 => next (layer n)

private theorem rank_snoc (m : List Bool) (bit : Bool) :
    MaskCode.rank (m ++ [bit]) = MaskCode.step (MaskCode.rank m) bit := by
  simp only [MaskCode.rank,List.foldl_append,List.foldl_cons,List.foldl_nil]

private theorem mem_layer (n : Nat) (i : Fin 40) :
    i ∈ layer n ↔ ∃ m : List Bool, m.length = n ∧ MaskCode.rank m = i := by
  induction n generalizing i with
  | zero => simp [layer,MaskCode.rank,eq_comm]
  | succ n ih =>
    rw [layer,mem_next]
    constructor
    · rintro ⟨j,h,bit,rfl⟩
      obtain ⟨m,len,rfl⟩ := (ih j).mp h
      exact ⟨m ++ [bit],by simp [len],rank_snoc m bit⟩
    · rintro ⟨m,len,rfl⟩
      have nonempty : m ≠ [] := by intro eq; simp [eq] at len
      refine ⟨MaskCode.rank m.dropLast,(ih _).mpr ⟨_,by simp [len],rfl⟩,m.getLast nonempty,?_⟩
      rw [← rank_snoc,List.dropLast_concat_getLast]

private theorem layer_distinct (n : Nat) : (layer n).Nodup := by
  cases n with
  | zero => simp [layer]
  | succ _ => exact eraseDupsLoop_distinct _ [] List.nodup_nil

/-- The whole ordered list recurs. Its cardinality alone would not
    suffice to certify future behavior. -/
private theorem cycle (n : Nat) (long : 9 ≤ n) : layer (n+3) = layer n := by
  induction long with
  | refl => decide +kernel
  | step _ ih => exact congrArg next ih

private def phase (n : Nat) := if n < 9 then n else 9+n%3

private theorem layer_phase (n : Nat) : layer (phase n) = layer n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases early : n < 12
    · rw [show phase n = n by unfold phase; split <;> omega]
    · rw [show phase n = phase (n-3) by unfold phase; split <;> split <;> omega,
        ih _ (by omega),← cycle (n-3) (by omega),Nat.sub_add_cancel (by omega)]

/-- At most eleven local transition rounds, independently of n. -/
def codes (n : Nat) := layer (phase n)

theorem mem_codes (n : Nat) (i : Fin 40) :
    i ∈ codes n ↔ ∃ m : List Bool, m.length = n ∧ MaskCode.rank m = i := by
  rw [codes,layer_phase,mem_layer]

theorem codes_distinct (n : Nat) : (codes n).Nodup := layer_distinct _

theorem period (n : Nat) (long : 9 ≤ n) : codes (n+3) = codes n := by
  rw [codes,codes,layer_phase,layer_phase,cycle n long]

def count : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 12
  | 5 => 14
  | 6 => 17
  | 7 => 19
  | 8 => 20
  | _ => 21

theorem count_stable (n : Nat) (long : 9 ≤ n) : count n = 21 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le long
  rw [Nat.add_comm]
  rfl

theorem codes_length (n : Nat) : (codes n).length = count n := by
  have small : ∀ i : Fin 12, (layer i.val).length = count i.val := by decide +kernel
  rw [codes,small ⟨phase n,by unfold phase; split <;> omega⟩]
  by_cases early : n < 9
  · simp [phase,early]
  · exact (count_stable _ (by dsimp only; unfold phase; split <;> omega)).trans
      (count_stable n (by omega)).symm

/-- Markers present at just one of the three eventual phases. -/
private def marker (r : Fin 3) : Fin 40 := if r.val = 0 then 13 else if r.val = 1 then 2 else 6

private theorem mark (r s : Fin 3) : marker r ∈ layer (9+s.val) ↔ r = s :=
  (by decide +kernel : ∀ i j : Fin 3, marker i ∈ layer (9+j.val) ↔ i = j) r s

theorem codes_phase {m n : Nat} (left : 9 ≤ m) (right : 9 ≤ n) :
    (∀ i, i ∈ codes m ↔ i ∈ codes n) ↔ m%3 = n%3 := by
  simp only [codes,phase,if_neg (Nat.not_lt_of_ge left),if_neg (Nat.not_lt_of_ge right)]
  constructor
  · intro same
    let r : Fin 3 := ⟨m%3,by omega⟩
    let s : Fin 3 := ⟨n%3,by omega⟩
    exact congrArg Fin.val ((mark r s).mp ((same _).mp ((mark r r).mpr rfl)))
  · intro eq
    rw [eq]
    exact fun _ => Iff.rfl

/-- All distinct endpoint tables for masks of the given length. -/
def tables (n : Nat) : List Transfer := (codes n).map MaskCode.decode

theorem mem_tables (n : Nat) (t : Transfer) :
    t ∈ tables n ↔ ∃ m : List Bool, m.length = n ∧ table m = t := by
  rw [tables,List.mem_map]
  constructor
  · rintro ⟨i,h,rfl⟩
    obtain ⟨m,len,rfl⟩ := (mem_codes n i).mp h
    exact ⟨m,len,(MaskCode.decode_rank m).symm⟩
  · rintro ⟨m,len,rfl⟩
    exact ⟨_,(mem_codes n _).mpr ⟨m,len,rfl⟩,MaskCode.decode_rank m⟩

theorem tables_distinct (n : Nat) : (tables n).Nodup :=
  List.pairwise_map.mpr ((codes_distinct n).imp fun ne eq => ne (MaskCode.decode_injective eq))

theorem tables_length (n : Nat) : (tables n).length = count n := by
  rw [tables,List.length_map,codes_length]

theorem tables_period (n : Nat) (long : 9 ≤ n) : tables (n+3) = tables n := by
  rw [tables,tables,period n long]

private theorem decoded (n : Nat) (i : Fin 40) :
    MaskCode.decode i ∈ tables n ↔ i ∈ codes n := by
  rw [tables,List.mem_map]
  constructor
  · rintro ⟨j,h,eq⟩
    exact MaskCode.decode_injective eq ▸ h
  · exact fun h => ⟨i,h,rfl⟩

/-- The eventual three phases are genuinely different sets of tables,
    although their cardinalities agree. -/
theorem tables_phase {m n : Nat} (left : 9 ≤ m) (right : 9 ≤ n) :
    (∀ t, t ∈ tables m ↔ t ∈ tables n) ↔ m%3 = n%3 := by
  rw [← codes_phase left right]
  constructor
  · intro same i
    rw [← decoded,← decoded,same]
  · intro same t
    simp only [tables,List.mem_map,same]

/-- The reader knows n. Index only the reachable states of its layer. -/
def number (n : Nat) (m : List Bool) (len : m.length = n) : Fin (count n) :=
  ⟨(codes n).idxOf (MaskCode.rank m),by
    rw [← codes_length]
    exact List.idxOf_lt_length ((mem_codes n _).mpr ⟨m,len,rfl⟩)⟩

def unpack (n : Nat) (i : Fin (count n)) : Fin 40 :=
  (codes n)[i.val]'(by rw [codes_length]; exact i.isLt)

private theorem lookup (xs : List (Fin 40)) (i : Fin 40) (mem : i ∈ xs) :
    xs[xs.idxOf i]? = some i := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases same : a = i
    · subst a; simp
    · have inside := (List.mem_cons.mp mem).resolve_left (Ne.symm same)
      simpa only [List.idxOf_cons,beq_iff_eq,cond_eq_if,if_neg same,List.getElem?_cons_succ]
        using ih inside

theorem unpack_number (n : Nat) (m : List Bool) (len : m.length = n) :
    unpack n (number n m len) = MaskCode.rank m := by
  have h := (mem_codes n _).mpr ⟨m,len,rfl⟩
  have eq := lookup _ _ h
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length h)] at eq
  exact Option.some.inj eq

/-- One payload must support every entry of the endpoint table. -/
def Service (n : Nat) (α : Type) : Prop :=
  ∃ (save : (m : List Bool) → m.length = n → α) (read : α → Pair → Pair → Bool),
    ∀ m h l r, read (save m h) l r = entry (table m) l r

private theorem tabulate_entry (m : List Bool) : ContiguousSeam.CountTransfer.tabulate (entry (table m)) = table m := by
  have eta (f : Pair → Pair → Bool) : entry (ContiguousSeam.CountTransfer.tabulate f) = f :=
    funext fun l => funext fun r => ContiguousSeam.CountTransfer.read_tabulate f l r
  cases m <;> simp only [table_nil,table_cons,ContiguousSeam.CountTransfer.identity,
    ContiguousSeam.CountTransfer.join,eta]

theorem capacity (n k : Nat) : Service n (Fin k) ↔ count n ≤ k := by
  constructor
  · rintro ⟨save,read,ok⟩
    have sub (t : Transfer) (mem : t ∈ tables n) :
        t ∈ (List.finRange k).map (fun i => ContiguousSeam.CountTransfer.tabulate (read i)) := by
      obtain ⟨m,h,rfl⟩ := (mem_tables n t).mp mem
      refine List.mem_map.mpr ⟨save m h,mem_finRange _,?_⟩
      have same : read (save m h) = entry (table m) := funext fun l => funext (ok m h l)
      exact (congrArg ContiguousSeam.CountTransfer.tabulate same).trans (tabulate_entry _)
    simpa only [tables_length,List.length_map,List.length_finRange] using
      nodup_length_of_subset _ _ (tables_distinct n) sub
  · intro fits
    refine ⟨fun m h => Fin.castLE fits (number n m h),fun i l r =>
      if small : i.val < count n then entry (MaskCode.decode (unpack n ⟨i.val,small⟩)) l r else false,?_⟩
    intro m h l r
    dsimp only
    rw [dif_pos (show (Fin.castLE fits (number n m h)).val < count n from (number n m h).isLt)]
    change entry (MaskCode.decode (unpack n (number n m h))) l r = _
    rw [unpack_number,MaskCode.decode_rank]

def minBits (n : Nat) := if n < 4 then n else if n < 6 then 4 else 5

private theorem bit_bounds (n : Nat) :
    count n ≤ 2^(minBits n) ∧ (0 < minBits n → 2^(minBits n-1) < count n) := by
  by_cases early : n < 9
  · have small : ∀ i : Fin 9, count i.val ≤ 2^(minBits i.val) ∧
        (0 < minBits i.val → 2^(minBits i.val-1) < count i.val) := by decide +kernel
    exact small ⟨n,early⟩
  · rw [count_stable _ (by omega),show minBits n = 5 by rw [minBits,if_neg (by omega),if_neg (by omega)]]
    decide

theorem bits (n w : Nat) : Service n (BitVec w) ↔ minBits n ≤ w := by
  obtain ⟨upper,lower⟩ := bit_bounds n
  constructor
  · rintro ⟨save,read,ok⟩
    have fits := (capacity n (2^w)).mp
      ⟨fun m h => (save m h).toFin,fun i => read (BitVec.ofFin i),ok⟩
    apply Nat.le_of_not_lt
    intro short
    have bound := Nat.pow_le_pow_right (by decide : 0 < 2) (show w ≤ minBits n-1 by omega)
    exact Nat.not_le_of_gt (lower (by omega)) (Nat.le_trans fits bound)
  · intro fits
    obtain ⟨save,read,ok⟩ := (capacity n (2^w)).mpr
      (Nat.le_trans upper (Nat.pow_le_pow_right (by decide : 0 < 2) fits))
    exact ⟨fun m h => BitVec.ofFin (save m h),fun i => read i.toFin,ok⟩

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.MaskLength
