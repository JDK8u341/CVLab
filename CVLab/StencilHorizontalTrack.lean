import CVLab.StencilVerticalTrack

namespace CVLab.StencilCompletion

def swapAxes (p : Point) : Point := (p.2,p.1)

theorem step_swapAxes (r : Rule) (seed : Config) (p : Point) :
    step r (seed ∘ swapAxes) p = step r seed (swapAxes p) := by
  have perm : (moore.map swapAxes).Perm moore := by decide
  have after := (perm.filter (fun d => seed (add (swapAxes p) d))).length_eq
  rw [List.filter_map,List.length_map] at after
  have rel (d : Point) : swapAxes (add p d) = add (swapAxes p) (swapAxes d) := rfl
  simp [step,neighborCount,Function.comp_def,rel,← after]

def observeColumn (high : Bool) (seed : Config) (y x : Int) : Row3 :=
  let after := step (rule high) seed
  makeRow (after (x,y-1)) (after (x,y)) (after (x,y+1))

def layColumns (y base : Int) (columns : List Row5) : Config :=
  shift (0,y) (layRows base columns ∘ swapAxes)

private def columnFrame (y : Int) (seed : Config) : Config :=
  shift (0,-y) seed ∘ swapAxes

def inputColumn (seed : Config) (y x : Int) : Row5 :=
  inputRow (columnFrame y seed) x

theorem observeColumn_local (high : Bool) (seed : Config) (y x : Int) :
    observeColumn high seed y x =
      middleRow high (inputColumn seed y (x-1)) (inputColumn seed y x) (inputColumn seed y (x+1)) := by
  have same : observeRow high (columnFrame y seed) x = observeColumn high seed y x := by
    simp only [observeRow,columnFrame,step_swapAxes,step_shift,shift,swapAxes,sub,Prod.fst,Prod.snd,
      Int.sub_zero,Int.sub_neg,Int.zero_add,observeColumn]
    rw [show -1+y = y-1 by omega,show 1+y = y+1 by omega]
  rw [← same,observeRow_local]
  rfl

theorem inputColumn_lay_at (y base : Int) (columns : List Row5) (i : Fin columns.length) :
    inputColumn (layColumns y base columns) y (base+(i.val : Int)) = columns[i.val] := by
  have same : columnFrame y (layColumns y base columns) = layRows base columns := by
    funext p
    simp only [columnFrame,layColumns,Function.comp_apply,shift,sub,swapAxes,Prod.fst,Prod.snd,Int.sub_zero]
    rw [show p.1- -y-y = p.1 by omega]
  exact (congrArg (fun seed => inputRow seed (base+(i.val : Int))) same).trans (layRows_fits base columns i)

theorem observeColumn_lay (high : Bool) (y base x : Int) (columns : List Row5) :
    observeColumn high (layColumns y base columns) y x = observeRow high (layRows base columns) x := by
  simp only [observeColumn,layColumns,step_shift,shift,step_swapAxes,observeRow,sub,swapAxes,Prod.fst,
    Prod.snd,Int.sub_zero,Int.sub_self,show y-1-y = -1 by omega,show y+1-y = 1 by omega]

def outputColumn (raw : Mask) (c : Fin 3) : Row3 :=
  makeRow (raw.val.testBit (outputIndex 0 c).val) (raw.val.testBit (outputIndex 1 c).val)
    (raw.val.testBit (outputIndex 2 c).val)

private theorem code258_columns (high : Bool) (raw : Mask) :
    (representative high raw == 258) =
      (outputColumn raw 0 == 0 && outputColumn raw 1 == 3 && outputColumn raw 2 == 0) := by
  rw [code258_rows]
  exact (by decide +kernel : ∀ raw : Mask,
    (outputRow raw 0 == 2 && outputRow raw 1 == 2 && outputRow raw 2 == 0) =
      (outputColumn raw 0 == 0 && outputColumn raw 1 == 3 && outputColumn raw 2 == 0)) raw

theorem observeColumn258 (high : Bool) (seed : Config) (x y : Int) :
    (timedCode high 1 (x,y) seed == 258) =
      (observeColumn high seed y (x-1) == 0 && observeColumn high seed y x == 3 &&
        observeColumn high seed y (x+1) == 0) := by
  let next := step (rule high) seed
  let raw := readMask (x,y) next
  have reading (r c : Fin 3) :
      raw.val.testBit (outputIndex r c).val = next (x+((c.val : Int)-1),y+((r.val : Int)-1)) := by
    rw [show raw = readMask (x,y) next from rfl,readMask_bit]
    have row := congrArg Prod.snd (outputOffset r c)
    have col := congrArg Prod.fst (outputOffset r c)
    simp only [add,Prod.fst,Prod.snd,Int.zero_add] at row col ⊢
    rw [col,row]
  have column (c : Fin 3) :
      outputColumn raw c = observeColumn high seed y (x+((c.val : Int)-1)) := by
    unfold outputColumn observeColumn
    rw [reading 0,reading 1,reading 2]
    change makeRow (next (_,y+(-1))) (next (_,y+0)) (next (_,y+1)) = _
    rw [Int.add_neg_eq_sub,Int.add_zero]
  change (representative high raw == 258) = _
  rw [code258_columns,column 0,column 1,column 2]
  change (observeColumn high seed y (x+(-1)) == 0 && observeColumn high seed y (x+0) == 3 &&
    observeColumn high seed y (x+1) == 0) = _
  rw [Int.add_neg_eq_sub,Int.add_zero]

theorem horizontal258_min_spacing (high : Bool) (seed : Config) (x z y : Int)
    (ordered : x < z) (first : (timedCode high 1 (x,y) seed == 258) = true)
    (second : (timedCode high 1 (z,y) seed == 258) = true) : x+2 ≤ z := by
  rw [observeColumn258] at first second
  simp only [Bool.and_eq_true,beq_iff_eq] at first second
  apply Classical.byContradiction
  intro close
  have same : z = x+1 := by omega
  rw [same] at second
  exact (by decide : (0 : Row3) ≠ 3) (first.2.symm.trans second.1.2)

def horizontalWord : Nat → List Row3
  | 0 => [3,0]
  | 1 => [3,0,0]
  | n+2 => horizontalWord n ++ [3,0]

def horizontalSeam : RowSeam := (9,22)

private def gapTwo (high : Bool) : RowFragment high horizontalSeam horizontalSeam [3,0] :=
  ⟨[9,22],by cases high <;> decide +kernel⟩

private def gapThree (high : Bool) : RowFragment high horizontalSeam horizontalSeam [3,0,0] :=
  ⟨[25,9,22],by cases high <;> decide +kernel⟩

private def leading (high : Bool) : RowFragment high (12,9) horizontalSeam [0] :=
  ⟨[22],by cases high <;> decide +kernel⟩

def horizontalGap (high : Bool) : (extra : Nat) → RowFragment high horizontalSeam horizontalSeam (horizontalWord extra)
  | 0 => gapTwo high
  | 1 => gapThree high
  | n+2 => (horizontalGap high n).attach (gapTwo high)

private theorem horizontalWord_length (extra : Nat) : (horizontalWord extra).length = extra+2 := by
  match extra with
  | 0 | 1 => rfl
  | n+2 => simp only [horizontalWord,List.length_append,List.length_cons,List.length_nil,horizontalWord_length n]

private theorem horizontalWord_start (extra : Nat) : ∃ tail, horizontalWord extra = 3::0::tail := by
  match extra with
  | 0 => exact ⟨[],rfl⟩
  | 1 => exact ⟨[0],rfl⟩
  | n+2 =>
    obtain ⟨tail,shape⟩ := horizontalWord_start n
    exact ⟨tail++[3,0],by simp only [horizontalWord,shape,List.cons_append]⟩

private theorem horizontalWord_end (extra : Nat) :
    ∃ head, horizontalWord extra = head++[0] ∧ head.length = extra+1 := by
  match extra with
  | 0 => exact ⟨[3],rfl,rfl⟩
  | 1 => exact ⟨[3,0],rfl,rfl⟩
  | n+2 =>
    refine ⟨horizontalWord n ++ [3],by simp only [horizontalWord,List.append_assoc,List.cons_append,List.nil_append],?_⟩
    simp only [List.length_append,List.length_cons,List.length_nil,horizontalWord_length]

def horizontalOffsets : List Nat → List Nat
  | [] => [0]
  | n::rest => 0 :: (horizontalOffsets rest).map (fun i => n+2+i)

def horizontalTrack (high : Bool) : (extras : List Nat) →
    RowFragment high horizontalSeam horizontalSeam (extras.flatMap horizontalWord ++ [3,0])
  | [] => gapTwo high
  | n::rest => by
    simpa only [List.flatMap_cons,List.append_assoc] using (horizontalGap high n).attach (horizontalTrack high rest)

private theorem horizontal_mark (extras : List Nat) (i : Nat) (picked : i ∈ horizontalOffsets extras) :
    ∃ before after, before.length = i ∧ 0 :: (extras.flatMap horizontalWord ++ [3,0]) = before ++ [0,3,0] ++ after := by
  induction extras generalizing i with
  | nil =>
    rw [horizontalOffsets,List.mem_singleton] at picked
    subst i
    exact ⟨[],[],rfl,rfl⟩
  | cons n tail ih =>
    simp only [horizontalOffsets,List.mem_cons,List.mem_map] at picked
    rcases picked with rfl | ⟨j,present,rfl⟩
    · obtain ⟨rest,shape⟩ := horizontalWord_start n
      refine ⟨[],rest++(tail.flatMap horizontalWord ++ [3,0]),rfl,?_⟩
      simp only [List.flatMap_cons,List.append_assoc,shape,List.cons_append,List.nil_append]
    · obtain ⟨head,finish,len⟩ := horizontalWord_end n
      obtain ⟨before,after,count,split⟩ := ih j present
      refine ⟨(0::head)++before,after,by simp only [List.length_append,List.length_cons,len,count],?_⟩
      calc
        0 :: ((n::tail).flatMap horizontalWord ++ [3,0]) =
            (0::head) ++ (0 :: (tail.flatMap horizontalWord ++ [3,0])) := by
              simp only [List.flatMap_cons,finish,List.append_assoc,List.cons_append,List.nil_append]
        _ = ((0::head)++before) ++ [0,3,0] ++ after := by rw [split]; simp only [List.append_assoc]

/-- Arbitrary gaps of at least two between requested windows at one height.
    Extra copies can occur at the joins of the two- and three-column words. -/
theorem horizontalTrack_realized (high : Bool) (base y : Int) (extras : List Nat) :
    ∃ seed : Config, ∀ i ∈ horizontalOffsets extras, (timedCode high 1 (base+(i : Int)+2,y) seed == 258) = true := by
  let fr := (leading high).attach (horizontalTrack high extras)
  let columns := 12 :: 9 :: fr.fill
  refine ⟨layColumns y base columns,?_⟩
  intro i member
  obtain ⟨before,after,len,split⟩ := horizontal_mark extras i member
  have atCol (j : Fin 3) : observeColumn high (layColumns y base columns) y (base+(↑(i+j.val) : Int)+1) =
      ([0,3,0] : List Row3)[j.val] := by
    have bound : i+j.val < (0 :: (extras.flatMap horizontalWord ++ [3,0])).length := by
      have small := j.isLt
      rw [split]
      simp only [List.length_append,List.length_cons,List.length_nil,len]
      omega
    rw [observeColumn_lay]
    have reads := fr.at (layRows base columns) base (layRows_fits base columns) (i+j.val) bound
    have indexed : (0 :: (extras.flatMap horizontalWord ++ [3,0]))[i+j.val] = ([0,3,0] : List Row3)[j.val] := by
      subst i
      simp only [List.append_assoc] at split
      simp only [split,List.getElem_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
      exact List.getElem_append_left (show j.val < ([0,3,0] : List Row3).length from j.isLt)
    exact reads.trans indexed
  rw [observeColumn258]
  have l := atCol 0
  have c := atCol 1
  have r := atCol 2
  change observeColumn high (layColumns y base columns) y (base+(↑(i+0) : Int)+1) = 0 at l
  change observeColumn high (layColumns y base columns) y (base+(↑(i+1) : Int)+1) = 3 at c
  change observeColumn high (layColumns y base columns) y (base+(↑(i+2) : Int)+1) = 0 at r
  have a : observeColumn high (layColumns y base columns) y (base+(i : Int)+2-1) = 0 := by
    rw [show base+(i : Int)+2-1 = base+↑(i+0)+1 by omega,l]
  have b : observeColumn high (layColumns y base columns) y (base+(i : Int)+2) = 3 := by
    rw [show base+(i : Int)+2 = base+↑(i+1)+1 by omega,c]
  have d : observeColumn high (layColumns y base columns) y (base+(i : Int)+2+1) = 0 := by
    rw [show base+(i : Int)+2+1 = base+↑(i+2)+1 by omega,r]
  rw [a,b,d]
  rfl

end CVLab.StencilCompletion
