import CVLab.StencilVerticalSeam

namespace CVLab.StencilCompletion

def readRows (high : Bool) (seed : Config) (base : Int) (count : Nat) : List Row3 :=
  List.ofFn fun i : Fin count => observeRow high seed (base+(i.val : Int)+1)

@[simp] theorem readRows_length (high : Bool) (seed : Config) (base : Int) (count : Nat) :
    (readRows high seed base count).length = count := by
  exact List.length_ofFn

theorem readRows_at (high : Bool) (seed : Config) (base : Int) {count i : Nat} (inside : i < count) :
    (readRows high seed base count)[i]'(by simpa using inside) =
      observeRow high seed (base+(i : Int)+1) := by
  exact List.getElem_ofFn _

theorem readRows_succ (high : Bool) (seed : Config) (base : Int) (n : Nat) :
    readRows high seed base (n+1) =
      observeRow high seed (base+1) :: readRows high seed (base+1) n := by
  simp only [readRows,List.ofFn_succ,Fin.val_zero,Int.natCast_zero,Int.add_zero,Fin.val_succ]
  congr 1
  apply congrArg List.ofFn
  funext i
  rw [show base+(↑(i.val+1) : Int)+1 = base+1+(i.val : Int)+1 by omega]

theorem readRows_play (high : Bool) (seed : Config) (base : Int) (start : RowSeam) (fill : List Row5)
    (valid : RowFits seed base (start.1 :: start.2 :: fill)) :
    readRows high seed base fill.length = (playRows high start fill).1 := by
  apply List.ext_getElem (by simp [playRows_length])
  intro i inside _
  have index : i < fill.length := by simpa using inside
  rw [readRows_at high seed base index]
  exact playRows_observe high seed base start fill valid i index

def gatherRows (seed : Config) (base : Int) (count : Nat) : List Row5 :=
  (List.range count).map fun (i : Nat) => inputRow seed (base+(i : Int))

@[simp] theorem gatherRows_length (seed : Config) (base : Int) (count : Nat) :
    (gatherRows seed base count).length = count := by
  simp [gatherRows]

/-- The typed path system is complete for finite words read from this strip
    in one time step. The bounds outside the strip are unrestricted. -/
theorem rowFragment_complete (high : Bool) (seed : Config) (base : Int) (count : Nat) :
    ∃ exit, Nonempty (RowFragment high (inputRow seed base,inputRow seed (base+1)) exit
      (readRows high seed base count)) := by
  let fill := gatherRows seed (base+2) count
  let entry : RowSeam := (inputRow seed base,inputRow seed (base+1))
  have valid : RowFits seed base (entry.1 :: entry.2 :: fill) := by
    intro i
    rcases i with ⟨n,bound⟩
    cases n with
    | zero => simp [entry]
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        have whereAt : base+((n+1+1 : Nat) : Int) = base+2+(n : Int) := by omega
        simp only [whereAt,List.getElem_cons_succ,fill,gatherRows,List.getElem_map,List.getElem_range]
  have replay := readRows_play high seed base entry fill valid
  rw [show fill.length = count from gatherRows_length _ _ _] at replay
  refine ⟨(playRows high entry fill).2,⟨⟨fill,?_⟩⟩⟩
  exact Prod.ext replay.symm rfl

def gapWord (extra : Nat) : List Row3 := [2,2,0] ++ List.replicate extra 0

theorem gapWord_length (extra : Nat) : (gapWord extra).length = 3+extra := by
  simp [gapWord, Nat.add_comm 3 extra]

def trackSeam : RowSeam := (0,6)

private def gapThree (high : Bool) : RowFragment high trackSeam trackSeam (gapWord 0) :=
  ⟨[7,0,6],by cases high <;> decide +kernel⟩

private def gapFour (high : Bool) : RowFragment high trackSeam trackSeam (gapWord 1) :=
  ⟨[8,0,0,6],by cases high <;> decide +kernel⟩

private def blankPair (high : Bool) : RowFragment high trackSeam trackSeam [0,0] :=
  ⟨[0,6],by cases high <;> decide +kernel⟩

private theorem gapWord_extend (n : Nat) : gapWord n ++ [0,0] = gapWord (n+2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    injection ih with ih
    simp only [gapWord,List.cons_append,List.nil_append,List.replicate_succ] at *
    simp_all

/-- A prescribed gap of length 3+extra returns exactly the same seam. -/
def gapFragment (high : Bool) : (extra : Nat) → RowFragment high trackSeam trackSeam (gapWord extra)
  | 0 => gapThree high
  | 1 => gapFour high
  | n+2 => gapWord_extend n ▸ (gapFragment high n).attach (blankPair high)

def gapTrack (high : Bool) : (extras : List Nat) →
    RowFragment high trackSeam trackSeam (extras.flatMap gapWord)
  | [] => ⟨[],rfl⟩
  | n::rest => (gapFragment high n).attach (gapTrack high rest)

def trackOffsets : List Nat → List Nat
  | [] => []
  | n::rest => 0 :: (trackOffsets rest).map (fun i => 3+n+i)

theorem track_window (extras : List Nat) (i : Nat) (picked : i ∈ trackOffsets extras) :
    ∃ earlier suffix, earlier.length = i ∧
      extras.flatMap gapWord = earlier ++ [2,2,0] ++ suffix := by
  induction extras generalizing i with
  | nil => simp [trackOffsets] at picked
  | cons extra rest ih =>
    simp only [trackOffsets,List.mem_cons,List.mem_map] at picked
    rcases picked with rfl | ⟨j,member,rfl⟩
    · exact ⟨[],List.replicate extra 0 ++ rest.flatMap gapWord,rfl,rfl⟩
    · obtain ⟨earlier,suffix,len,split⟩ := ih j member
      refine ⟨gapWord extra ++ earlier,suffix,?_,?_⟩
      · simp [gapWord_length,len]
      · simp only [List.flatMap_cons,split,List.append_assoc]

/-- An exact mixed spacing construction in the plane for either rule. -/
theorem gapTrack_realized (high : Bool) (base : Int) (extras : List Nat) :
    ∃ seed : Config, ∀ i ∈ trackOffsets extras,
      (timedCode high 1 (0,base+(i : Int)+2) seed == 258) = true := by
  let fr := gapTrack high extras
  let rows := trackSeam.1 :: trackSeam.2 :: fr.fill
  let seed := layRows base rows
  refine ⟨seed,?_⟩
  intro i member
  obtain ⟨earlier,suffix,length,split⟩ := track_window extras i member
  have atRow (j : Fin 3) : observeRow high seed (base+(↑(i+j.val) : Int)+1) =
      ([2,2,0] : List Row3)[j.val] := by
    have bound : i+j.val < (extras.flatMap gapWord).length := by
      have small := j.isLt
      simp only [split,List.length_append,length]
      simp
      omega
    have reads := fr.at seed base (layRows_fits base rows) (i+j.val) bound
    have indexed : (extras.flatMap gapWord)[i+j.val] =
        ([2,2,0] : List Row3)[j.val] := by
      subst i
      simp only [List.append_assoc] at split
      simp only [split,List.getElem_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
      exact List.getElem_append_left (show j.val < ([2,2,0] : List Row3).length from j.isLt)
    exact reads.trans indexed
  rw [observe258]
  have lo : observeRow high seed (base+(i : Int)+2-1) = 2 := by
    rw [show base+(i : Int)+2-1 = base+↑(i+0)+1 by omega]
    exact atRow 0
  have md : observeRow high seed (base+(i : Int)+2) = 2 := by
    rw [show base+(i : Int)+2 = base+↑(i+1)+1 by omega]
    exact atRow 1
  have hi : observeRow high seed (base+(i : Int)+2+1) = 0 := by
    rw [show base+(i : Int)+2+1 = base+↑(i+2)+1 by omega]
    exact atRow 2
  rw [lo,md,hi]
  rfl

theorem overlap258_min_spacing (high : Bool) (seed : Config) (y z : Int)
    (above : y < z) (first : (timedCode high 1 (0,y) seed == 258) = true)
    (second : (timedCode high 1 (0,z) seed == 258) = true) : y+3 ≤ z := by
  rw [observe258] at first second
  simp only [Bool.and_eq_true,beq_iff_eq] at first second
  have dead := first.2
  apply Classical.byContradiction
  intro near
  have gap : z = y+1 ∨ z = y+2 := by omega
  rcases gap with rfl | rfl
  · exact (by decide : (2 : Row3) ≠ 0) (second.1.2.symm.trans dead)
  · have alive := second.1.1
    rw [show y+2-1 = y+1 by omega] at alive
    exact (by decide : (2 : Row3) ≠ 0) (alive.symm.trans dead)

end CVLab.StencilCompletion
