import CVLab.RectangularCausalCut

namespace CVLab.GridSeparator

abbrev Point (a b c : Nat) := Fin a × Fin b × Fin c

def product {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun x => ys.map fun y => (x,y)

theorem product_length {α β : Type} (xs : List α) (ys : List β) :
    (product xs ys).length = xs.length*ys.length := by
  simp only [product,List.length_flatMap,List.length_map,List.map_const',List.sum_replicate_nat]

theorem mem_product {α β : Type} (xs : List α) (ys : List β) (p : α × β) :
    p ∈ product xs ys ↔ p.1 ∈ xs ∧ p.2 ∈ ys := by
  constructor
  · intro seen
    obtain ⟨x,lx,inside⟩ := List.mem_flatMap.mp seen
    obtain ⟨y,ly,rfl⟩ := List.mem_map.mp inside
    exact ⟨lx,ly⟩
  · rintro ⟨lx,ly⟩
    exact List.mem_flatMap.mpr ⟨p.1,lx,List.mem_map.mpr ⟨p.2,ly,rfl⟩⟩

theorem product_distinct {α β : Type} (xs : List α) (ys : List β)
    (left : xs.Nodup) (right : ys.Nodup) : (product xs ys).Nodup := by
  apply RectangularCausalCut.flatten_distinct
  · intro x _
    exact List.pairwise_map.mpr (right.imp fun different same => different (congrArg Prod.snd same))
  · apply left.imp
    intro x y different p inX inY
    obtain ⟨_,_,eqX⟩ := List.mem_map.mp inX
    obtain ⟨_,_,eqY⟩ := List.mem_map.mp inY
    exact different ((congrArg Prod.fst eqX).trans (congrArg Prod.fst eqY).symm)

def points (a b c : Nat) : List (Point a b c) :=
  product (List.finRange a) (product (List.finRange b) (List.finRange c))

theorem points_all {a b c : Nat} (p : Point a b c) : p ∈ points a b c :=
  (mem_product ..).mpr ⟨mem_finRange _,(mem_product ..).mpr ⟨mem_finRange _,mem_finRange _⟩⟩

theorem points_distinct (a b c : Nat) : (points a b c).Nodup :=
  product_distinct _ _ (finRange_distinct _) (product_distinct _ _ (finRange_distinct _) (finRange_distinct _))

theorem points_length (a b c : Nat) : (points a b c).length = a*(b*c) := by
  simp only [points,product_length,List.length_finRange]

def Mixed {α : Type} (line : α → Bool) : Prop :=
  ∃ i j, line i ≠ line j

noncomputable def xLines {a b c : Nat} (color : Point a b c → Bool) : List (Fin b × Fin c) := by
  classical
  exact (product (List.finRange b) (List.finRange c)).filter
    (fun q => decide (Mixed fun x => color (x,q.1,q.2)))

noncomputable def yLines {a b c : Nat} (color : Point a b c → Bool) : List (Fin a × Fin c) := by
  classical
  exact (product (List.finRange a) (List.finRange c)).filter
    (fun q => decide (Mixed fun y => color (q.1,y,q.2)))

noncomputable def zLines {a b c : Nat} (color : Point a b c → Bool) : List (Fin a × Fin b) := by
  classical
  exact (product (List.finRange a) (List.finRange b)).filter
    (fun q => decide (Mixed fun z => color (q.1,q.2,z)))

theorem xLines_iff {a b c : Nat} (color : Point a b c → Bool) (q : Fin b × Fin c) :
    q ∈ xLines color ↔ Mixed (fun x => color (x,q.1,q.2)) := by
  simp only [xLines,List.mem_filter,decide_eq_true_eq,mem_product,mem_finRange,true_and]

theorem yLines_iff {a b c : Nat} (color : Point a b c → Bool) (q : Fin a × Fin c) :
    q ∈ yLines color ↔ Mixed (fun y => color (q.1,y,q.2)) := by
  simp only [yLines,List.mem_filter,decide_eq_true_eq,mem_product,mem_finRange,true_and]

theorem zLines_iff {a b c : Nat} (color : Point a b c → Bool) (q : Fin a × Fin b) :
    q ∈ zLines color ↔ Mixed (fun z => color (q.1,q.2,z)) := by
  simp only [zLines,List.mem_filter,decide_eq_true_eq,mem_product,mem_finRange,true_and]

theorem xLines_distinct {a b c : Nat} (color : Point a b c → Bool) : (xLines color).Nodup :=
  (product_distinct _ _ (finRange_distinct _) (finRange_distinct _)).filter _

theorem yLines_distinct {a b c : Nat} (color : Point a b c → Bool) : (yLines color).Nodup :=
  (product_distinct _ _ (finRange_distinct _) (finRange_distinct _)).filter _

theorem zLines_distinct {a b c : Nat} (color : Point a b c → Bool) : (zLines color).Nodup :=
  (product_distinct _ _ (finRange_distinct _) (finRange_distinct _)).filter _

def inside {a b c : Nat} (color : Point a b c → Bool) : List (Point a b c) :=
  (points a b c).filter color

def outside {a b c : Nat} (color : Point a b c → Bool) : List (Point a b c) :=
  (points a b c).filter (fun p => !color p)

theorem colors_length {a b c : Nat} (f : Point a b c → Bool) :
    (inside f).length+(outside f).length = a*(b*c) := by
  rw [← points_length]
  simpa only [inside,outside,List.length_append] using (List.filter_append_perm f (points a b c)).length_eq

private noncomputable def routedX {a b c : Nat} (f : Point a b c → Bool) :
    List (Point a b c × Point a b c) :=
  (product (xLines f) (product (List.finRange a) (points a b c))).map
    (fun (line,x,target) => ((x,line.1,line.2),target))

private noncomputable def routedY {a b c : Nat} (f : Point a b c → Bool) :
    List (Point a b c × Point a b c) :=
  (product (yLines f) (product (points a b c) (List.finRange b))).map
    (fun (line,free,y) => ((free.1,free.2.1,line.2),(line.1,y,free.2.2)))

private noncomputable def routedZ {a b c : Nat} (f : Point a b c → Bool) :
    List (Point a b c × Point a b c) :=
  (product (zLines f) (product (points a b c) (List.finRange c))).map
    (fun (line,start,z) => (start,(line.1,line.2,z)))

/-- Route opposite-color pairs by changing their three coordinates in order.
    The first changing segment lies on a mixed line. -/
theorem opposite_pairs_bound {a b c : Nat} (f : Point a b c → Bool) (w : Nat)
    (hx : (xLines f).length ≤ w) (hy : (yLines f).length ≤ w) (hz : (zLines f).length ≤ w) :
    (inside f).length*(outside f).length ≤ w*(a+b+c)*(a*(b*c)) := by
  classical
  have distinct := points_distinct a b c
  have contained (pair : Point a b c × Point a b c) (listed : pair ∈ product (inside f) (outside f)) :
      pair ∈ routedX f ++ routedY f ++ routedZ f := by
    rcases pair with ⟨⟨x,y,z⟩,⟨u,v,s⟩⟩
    obtain ⟨earlier,later⟩ := (mem_product ..).mp listed
    have left : f (x,y,z) = true := (List.mem_filter.mp earlier).2
    have right : f (u,v,s) = false := by simpa using (List.mem_filter.mp later).2
    by_cases xChange : f (x,y,z) ≠ f (u,y,z)
    · have lane := (xLines_iff f (y,z)).mpr ⟨x,u,xChange⟩
      apply List.mem_append.mpr
      left
      apply List.mem_append.mpr
      left
      exact List.mem_map.mpr ⟨((y,z),x,(u,v,s)),
        (mem_product ..).mpr ⟨lane,(mem_product ..).mpr ⟨mem_finRange _,points_all _⟩⟩,rfl⟩
    · by_cases yChange : f (u,y,z) ≠ f (u,v,z)
      · have lane := (yLines_iff f (u,z)).mpr ⟨y,v,yChange⟩
        apply List.mem_append.mpr
        left
        apply List.mem_append.mpr
        right
        exact List.mem_map.mpr ⟨((u,z),(x,y,s),v),
          (mem_product ..).mpr ⟨lane,(mem_product ..).mpr ⟨points_all _,mem_finRange _⟩⟩,rfl⟩
      · have zChange : f (u,v,z) ≠ f (u,v,s) := by
          intro same
          have eq := (Classical.byContradiction xChange).trans ((Classical.byContradiction yChange).trans same)
          rw [left,right] at eq
          contradiction
        have lane := (zLines_iff f (u,v)).mpr ⟨z,s,zChange⟩
        apply List.mem_append.mpr
        right
        exact List.mem_map.mpr ⟨((u,v),(x,y,z),s),
          (mem_product ..).mpr ⟨lane,(mem_product ..).mpr ⟨points_all _,mem_finRange _⟩⟩,rfl⟩
  have bound := nodup_length_of_subset _ _ (product_distinct (inside f) (outside f)
    (distinct.filter _) (distinct.filter _)) contained
  simp only [product_length,routedX,routedY,routedZ,List.length_append,List.length_map,
    List.length_finRange,points_length] at bound
  apply Nat.le_trans bound
  calc
    (xLines f).length*(a*(a*(b*c))) +
        (yLines f).length*(a*(b*c)*b) + (zLines f).length*(a*(b*c)*c) ≤
        w*(a*(a*(b*c))) + w*(a*(b*c)*b) + w*(a*(b*c)*c) :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hx) (Nat.mul_le_mul_right _ hy))
        (Nat.mul_le_mul_right _ hz)
    _ = w*(a+b+c)*(a*(b*c)) := by
      simp only [Nat.mul_add,Nat.add_mul]
      congr 1
      · congr 1 <;> ac_rfl
      · ac_rfl

theorem balanced_lines_bound {a b c : Nat} (f : Point a b c → Bool) (w : Nat)
    (nonempty : 0 < a*(b*c))
    (lo : a*(b*c) ≤ 3*(inside f).length)
    (hi : a*(b*c) ≤ 3*(outside f).length)
    (hx : (xLines f).length ≤ w) (hy : (yLines f).length ≤ w) (hz : (zLines f).length ≤ w) :
    a*(b*c) ≤ 9*(a+b+c)*w := by
  let vol := a*(b*c)
  have productBound := Nat.mul_le_mul lo hi
  have scaled := Nat.mul_le_mul_left 9 (opposite_pairs_bound f w hx hy hz)
  have normalized : (3*(inside f).length)*(3*(outside f).length) =
      9*((inside f).length*(outside f).length) := by
    calc
      _ = (3*3)*((inside f).length*(outside f).length) := by ac_rfl
      _ = _ := rfl
  rw [normalized] at productBound
  have final := Nat.le_trans productBound scaled
  change vol*vol ≤ 9*(w*(a+b+c)*vol) at final
  apply Nat.le_of_mul_le_mul_right (c := vol) _ nonempty
  simpa only [show 9*(w*(a+b+c)*vol) = (9*(a+b+c)*w)*vol by ac_rfl] using final

theorem smallest_section_bound (a b c w : Nat) (volume : 0 < a*(b*c))
    (carries : a*(b*c) ≤ 9*(a+b+c)*w) :
    min (a*b) (min (a*c) (b*c)) ≤ 27*w := by
  let side := max a (max b c)
  let cross := min (a*b) (min (a*c) (b*c))
  have eachA : a ≤ side := Nat.le_max_left ..
  have eachB : b ≤ side := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  have eachC : c ≤ side := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)
  have sidePositive : 0 < side := by
    have aPositive : 0 < a := Nat.pos_of_ne_zero (fun n => by simp [n] at volume)
    omega
  have fits : cross*side ≤ a*(b*c) := by
    have one : side = a ∨ side = b ∨ side = c := by
      unfold side
      by_cases ab : max b c ≤ a
      · exact Or.inl (Nat.max_eq_left ab)
      · rw [Nat.max_eq_right (by omega)]
        by_cases bc : c ≤ b
        · exact Or.inr (Or.inl (Nat.max_eq_left bc))
        · exact Or.inr (Or.inr (Nat.max_eq_right (by omega)))
    rcases one with useA | useB | useC
    · rw [useA,show a*(b*c) = (b*c)*a by ac_rfl]
      exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.min_le_right ..) (Nat.min_le_right ..))
    · rw [useB,show a*(b*c) = (a*c)*b by ac_rfl]
      exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.min_le_right ..) (Nat.min_le_left ..))
    · rw [useC,← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.min_le_left ..)
  have cap : 9*(a+b+c)*w ≤ (27*w)*side := by
    have sum : a+b+c ≤ 3*side := by omega
    calc
      _ ≤ (9*(3*side))*w := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ sum)
      _ = _ := by
        rw [← Nat.mul_assoc 9 3]
        change ((27*side)*w) = (27*w)*side
        ac_rfl
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans fits (Nat.le_trans carries cap)) sidePositive

end CVLab.GridSeparator
