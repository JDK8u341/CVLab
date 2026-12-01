import CVLab.SeamCountWitness

namespace CVLab.ContiguousSeam.CountTransfer
namespace SupportedCounts

abbrev CountMask := Vector Bool 4

private def viable (before after : Transfer) (allowed : CountSpec) (initial final : Pair → Bool) (count : Nat) : Bool :=
  searchPair fun l => searchPair fun r => searchPair fun p => searchPair fun q =>
    initial l && read before l p && (p.2 == q.1) && (tripleCount p.1 p.2 q.2 == count) &&
      allowed count && read after q r && final r

private def compile (initial final : Pair → Bool) (before : Transfer) :
    List (CountSpec × Transfer) → List CountMask
  | [] => []
  | (check,after)::tail =>
    (.ofFn fun (count : Fin 4) => viable before after check initial final count.val) ::
      compile initial final (join before (one check)) tail

def supports (checks : List CountSpec) (initial final : Pair → Bool) : List CountMask :=
  compile initial final identity (prepareSuffixes checks).2

private theorem viable_split (before after : List CountSpec) (allowed : CountSpec)
    (initial final : Pair → Bool) (count : Nat) :
    viable (scan before) (scan after) allowed initial final count =
      feasible (before ++ (fun actual => (actual == count) && allowed actual)::after) initial final := by
  apply Bool.eq_iff_iff.mpr
  simp only [viable,feasible,scan_append,scan,one,searchPair_exact,read_join,read_tabulate,
    Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨l,r,p,q,⟨⟨⟨⟨⟨inStart,first⟩,overlap⟩,value⟩,good⟩,later⟩,inEnd⟩
    exact ⟨l,inStart,r,inEnd,p,first,q,⟨overlap,value,value.symm ▸ good⟩,later⟩
  · rintro ⟨l,inStart,r,inEnd,p,first,q,⟨overlap,value,good⟩,later⟩
    exact ⟨l,r,p,q,⟨⟨⟨⟨⟨inStart,first⟩,overlap⟩,value⟩,value ▸ good⟩,later⟩,inEnd⟩

private theorem supports_split_aux (before after : List CountSpec) (allowed : CountSpec)
    (initial final : Pair → Bool) (seen : List CountSpec) :
    (compile initial final (scan seen) (prepareSuffixes (before ++ allowed::after)).2)[before.length]? =
      some (.ofFn fun (count : Fin 4) =>
        feasible ((seen++before) ++ (fun c => (c == count.val) && allowed c)::after) initial final) := by
  induction before generalizing seen with
  | nil =>
    simp only [List.nil_append,List.length_nil,prepareSuffixes,compile,List.getElem?_cons_zero,
      List.append_nil,prepareSuffixes_scan,viable_split]
  | cons h t prior =>
    simp only [List.cons_append,List.length_cons,prepareSuffixes,compile,List.getElem?_cons_succ]
    rw [← show scan (seen++[h]) = join (scan seen) (one h) by
      rw [scan_append,scan,scan,identity_right]]
    simpa only [List.append_assoc,List.singleton_append] using prior (seen++[h])

theorem supports_split (before after : List CountSpec) (allowed : CountSpec) (initial final : Pair → Bool) :
    (supports (before ++ allowed::after) initial final)[before.length]? =
      some (.ofFn fun (count : Fin 4) =>
        feasible (before ++ (fun c => (c == count.val) && allowed c)::after) initial final) := by
  simpa only [supports,scan,List.nil_append] using supports_split_aux before after allowed initial final []


private theorem prepared_length (checks : List CountSpec) : (prepareSuffixes checks).2.length = checks.length := by
  induction checks with
  | nil => rfl
  | cons check rest before => simp [prepareSuffixes,before]

private theorem compiled_length (initial final : Pair → Bool) (before : Transfer)
    (tables : List (CountSpec × Transfer)) : (compile initial final before tables).length = tables.length := by
  induction tables generalizing before with
  | nil => rfl
  | cons check tail prior =>
    rcases check with ⟨here,after⟩
    simp [compile,prior]

theorem supports_length (checks : List CountSpec) (initial final : Pair → Bool) :
    (supports checks initial final).length = checks.length := by
  simp only [supports,compiled_length,prepared_length]

/-- A possible input word with its two endpoint requirements. -/
def Accepted (checks : List CountSpec) (initial final : Pair → Bool) (row : Nat → Bool) : Prop :=
  initial (edgeBits row 0) = true ∧ final (edgeBits row checks.length) = true ∧ fits checks row

private def countAt (row : Nat → Bool) (x : Nat) : Nat :=
  tripleCount (row x) (row (x+1)) (row (x+2))

private theorem countAt_small (row : Nat → Bool) (x : Nat) : countAt row x < 4 := by
  unfold countAt tripleCount bit
  cases row x <;> cases row (x+1) <;> cases row (x+2) <;> decide

private theorem feasible_accepted (checks : List CountSpec) (initial final : Pair → Bool) :
    feasible checks initial final = true ↔ ∃ row, Accepted checks initial final row := by
  simp only [feasible,searchPair_exact,Bool.and_eq_true,scan_reads,Accepted]
  constructor
  · rintro ⟨_,begin,_,ending,row,rfl,rfl,okay⟩
    exact ⟨row,begin,ending,okay⟩
  · rintro ⟨row,begin,ending,okay⟩
    exact ⟨_,begin,_,ending,row,rfl,rfl,okay⟩

private theorem fits_pin (before after : List CountSpec) (check : CountSpec) (count : Nat)
    (row : Nat → Bool) :
    fits (before ++ (fun actual => (actual == count) && check actual)::after) row ↔
      fits (before ++ check::after) row ∧ countAt row before.length = count := by
  induction before generalizing row with
  | nil =>
    simp only [List.nil_append,List.length_nil,countAt,fits,Bool.and_eq_true,beq_iff_eq]
    exact ⟨fun ⟨⟨value,one⟩,rest⟩ => ⟨⟨one,rest⟩,value⟩,
      fun ⟨⟨one,rest⟩,value⟩ => ⟨⟨value,one⟩,rest⟩⟩
  | cons head rest prior =>
    simp only [List.cons_append,List.length_cons,fits,prior,countAt,← Nat.add_assoc,and_assoc]

private theorem supports_exact (checks : List CountSpec) (initial final : Pair → Bool) (x : Nat)
    (inside : x < checks.length) (c : Fin 4) :
    ((supports checks initial final)[x]'(by rw [supports_length]; exact inside))[c.val] = true ↔
      ∃ row, Accepted checks initial final row ∧ countAt row x = c.val := by
  let before := checks.take x
  let after := checks.drop (x+1)
  let here := checks[x]
  have size : before.length = x := List.length_take_of_le (by omega)
  have split : before ++ here::after = checks := by
    dsimp only [before,here,after]
    rw [← List.drop_eq_getElem_cons inside,List.take_append_drop]
  have read := supports_split before after here initial final
  rw [size,split,List.getElem?_eq_getElem (by simpa only [supports_length] using inside)] at read
  have changed : (supports checks initial final)[x]'(by rw [supports_length]; exact inside) =
      .ofFn fun (count : Fin 4) =>
        feasible (before ++ (fun n => (n == count.val) && here n)::after) initial final :=
    Option.some.inj read
  rw [changed,Vector.getElem_ofFn,feasible_accepted]
  have lengthSame : (before ++ (fun n => (n == c.val) && here n)::after).length = checks.length := by
    rw [← split]
    simp only [List.length_append,List.length_cons]
  simp only [Accepted,lengthSame,fits_pin,split,size,and_assoc]

/-- With fixed endpoint predicates, each position's supported counts
    determine the entire language of legal input words. -/
theorem supports_iff (a b : List CountSpec) (initial final : Pair → Bool) (size : a.length = b.length) :
    supports a initial final = supports b initial final ↔
      ∀ row, Accepted a initial final row ↔ Accepted b initial final row := by
  have transport (left right : List CountSpec) (sameLength : left.length = right.length)
      (same : supports left initial final = supports right initial final)
      (row : Nat → Bool) (accepted : Accepted left initial final row) : Accepted right initial final row := by
    refine ⟨accepted.1,by simpa only [← sameLength] using accepted.2.1,?_⟩
    apply (fits_iff_rows ..).mpr
    intro x
    have within : x.val < left.length := sameLength.symm ▸ x.isLt
    let count : Fin 4 := ⟨countAt row x.val,countAt_small row x.val⟩
    have supported := (supports_exact left initial final x.val within count).mpr ⟨row,accepted,rfl⟩
    have also : ((supports right initial final)[x.val]'(by rw [supports_length]; exact x.isLt))[count.val] = true := by
      have hit (mask : CountMask) : ((supports left initial final)[x.val]? = some mask) →
          (supports right initial final)[x.val]? = some mask := by
        rw [same]
        intro sameMask
        exact sameMask
      let mask := (supports left initial final)[x.val]'(by rw [supports_length]; exact within)
      have found := hit mask (List.getElem?_eq_getElem _)
      rw [List.getElem?_eq_getElem (by rw [supports_length]; exact x.isLt)] at found
      rw [Option.some.inj found]
      exact supported
    obtain ⟨witness,good,countMatch⟩ := (supports_exact right initial final x.val x.isLt count).mp also
    have reads := (fits_iff_rows ..).mp good.2.2 x
    change right[x] (countAt witness x.val) = true at reads
    rw [countMatch] at reads
    exact reads
  constructor
  · intro same row
    exact ⟨transport a b size same row,transport b a size.symm same.symm row⟩
  · intro same
    apply List.ext_getElem
    · simpa only [supports_length] using size
    · intro x left right
      apply Vector.ext
      intro i count
      have validA : x < a.length := by simpa only [supports_length] using left
      have validB : x < b.length := by simpa only [supports_length] using right
      apply Bool.eq_iff_iff.mpr
      rw [supports_exact a initial final x validA ⟨i,count⟩,
        supports_exact b initial final x validB ⟨i,count⟩]
      simp only [same]

/-- Read a cached language against a concrete row, leaving endpoint checks
    to the caller. -/
def acceptsCounts (masks : List CountMask) (row : Nat → Bool) : Bool :=
  masks.zipIdx.all fun (mask,x) => mask[countAt row x]?.getD false

theorem supports_replay (checks : List CountSpec) (initial final : Pair → Bool) (row : Nat → Bool) :
    Accepted checks initial final row ↔ initial (edgeBits row 0) = true ∧
      final (edgeBits row checks.length) = true ∧ acceptsCounts (supports checks initial final) row = true := by
  let masks := supports checks initial final
  have size : masks.length = checks.length := supports_length ..
  unfold acceptsCounts
  simp only [List.all_eq_true,List.mem_zipIdx_iff_getElem?]
  constructor
  · intro accepted
    refine ⟨accepted.1,accepted.2.1,?_⟩
    intro pair listed
    let x := pair.2
    have within : x < masks.length := by
      by_cases fit : x < masks.length
      · exact fit
      · have outside : masks.length ≤ x := by omega
        rw [List.getElem?_eq_none outside] at listed
        contradiction
    have inside : x < checks.length := size ▸ within
    have maskMatch : masks[x] = pair.1 :=
      Option.some.inj ((List.getElem?_eq_getElem within).symm.trans listed)
    have bit := (supports_exact checks initial final x inside ⟨countAt row x,countAt_small row x⟩).mpr
      ⟨row,accepted,rfl⟩
    change pair.1[countAt row x]?.getD false = true
    rw [← maskMatch,Vector.getElem?_eq_getElem (countAt_small row x)]
    exact bit
  · rintro ⟨begin,ending,checked⟩
    refine ⟨begin,ending,(fits_iff_rows checks row).mpr ?_⟩
    intro x
    have inside := x.isLt
    have within : x.val < masks.length := size.symm ▸ inside
    let count : Fin 4 := ⟨countAt row x.val,countAt_small row x.val⟩
    have read := checked (masks[x.val],x.val) (List.getElem?_eq_getElem within)
    change masks[x.val][count.val]?.getD false = true at read
    rw [Vector.getElem?_eq_getElem count.isLt] at read
    obtain ⟨witness,accepted,same⟩ := (supports_exact checks initial final x.val inside count).mp read
    have use := (fits_iff_rows ..).mp accepted.2.2 x
    change checks[x] (countAt witness x.val) = true at use
    rw [same] at use
    exact use

end SupportedCounts
end CVLab.ContiguousSeam.CountTransfer
