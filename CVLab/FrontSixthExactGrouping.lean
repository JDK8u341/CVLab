import CVLab.FrontSixthExactTree

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Diagram

open SeparatorTree (childBoundary mem_childBoundary childBoundary_subset)

variable {n : Nat}

/-- Duplicate the entire list at the root. -/
def whole (d : Diagram n) := join d d

/-- Put both occurrences of each check next to each other. The neutral
    leaf is doubled as well, keeping the two tree sizes identical. -/
def paired : Diagram n → Diagram n
  | .empty => whole .empty
  | .atom c => whole (.atom c)
  | .join l r => join l.paired r.paired

private theorem union_self {α : Type} [DecidableEq α] (s : List α) :
    regionUnion s s = s := by
  have nil : (s.filter fun p => !s.contains p) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p h
    simp [h]
  rw [regionUnion,nil,List.append_nil]

theorem whole_scope (d : Diagram n) : d.whole.tree.scope = d.tree.scope := by
  rw [whole,tree,SeparatorTree.scope,union_self]

theorem paired_scope (d : Diagram n) : d.paired.tree.scope = d.tree.scope := by
  induction d with
  | empty | atom => exact whole_scope _
  | join l r left right =>
    simp only [paired,tree,SeparatorTree.scope,left,right]

theorem paired_nodes (d : Diagram n) :
    d.paired.tree.nodeCount = d.whole.tree.nodeCount := by
  induction d with
  | empty | atom => rfl
  | join l r left right =>
    simp only [paired,whole,tree,SeparatorTree.nodeCount] at left right ⊢
    omega

/-- Permutation of the actual clauses preserves all multiplicities,
    including repeated operands inside a clause. -/
theorem paired_perm (d : Diagram n) : d.paired.clauses.Perm d.whole.clauses := by
  induction d with
  | empty | atom => exact List.Perm.refl _
  | join l r left right =>
    refine (left.append right).trans ?_
    simp only [whole,clauses,List.append_assoc]
    exact (List.perm_append_comm_assoc _ _ _).append_left _

theorem paired_requests (d : Diagram n) :
    (d.paired.clauses.map Clause.request).Perm (d.whole.clauses.map Clause.request) :=
  d.paired_perm.map _

theorem whole_sat (d : Diagram n) (b : Fin n → Bool) :
    Satisfies d.whole.clauses b ↔ Satisfies d.clauses b := by
  simp only [Satisfies,whole,clauses,List.forall_mem_append,and_self]

theorem paired_sat (d : Diagram n) (b : Fin n → Bool) :
    Satisfies d.paired.clauses b ↔ Satisfies d.clauses b := by
  rw [← whole_sat d b]
  simp only [Satisfies,d.paired_perm.mem_iff]

theorem regroup_solves (d : Diagram n) (pins : List (Fin n)) (b x : Fin n → Bool) :
    d.paired.Solves pins b x ↔ d.whole.Solves pins b x := by
  rw [Solves,Solves,paired_sat,whole_sat]

theorem regroup_joint (d : Diagram n) (z : Fin n → Nat) (x : Fin n → Input) :
    Joint (d.paired.clauses.map Clause.request) z x ↔
      Joint (d.whole.clauses.map Clause.request) z x := by
  simp only [Joint,d.paired_requests.mem_iff]

private theorem projected {α : Type} [DecidableEq α] {b s : List α} (distinct : b.Nodup)
    (inside : s.Nodup) (other : List α) : (childBoundary b s other).Nodup :=
  regionUnion_distinct _ _ (distinct.filter _) (inside.filter _)

/-- Every internal separator lies in its subtree scope. -/
private theorem width_le_scope (d : Diagram n) (b : List CVLab.Point)
    (distinct : b.Nodup) (inside : b ⊆ d.tree.scope) :
    d.tree.width b ≤ d.tree.scope.length := by
  induction d generalizing b with
  | empty | atom =>
    exact Nat.max_le.mpr ⟨nodup_length_of_subset _ _ distinct (fun _ h => inside h),Nat.le_refl _⟩
  | join l r left right =>
    have bound := nodup_length_of_subset _ _ distinct (fun _ h => inside h)
    have dl := l.tree.scope_nodup l.distinct
    have dr := r.tree.scope_nodup r.distinct
    have lo := childBoundary_subset b l.tree.scope r.tree.scope
    have ro := childBoundary_subset b r.tree.scope l.tree.scope
    have lc := projected distinct dl r.tree.scope
    have rc := projected distinct dr l.tree.scope
    have lb := left _ lc (fun {_} => lo _)
    have rb := right _ rc (fun {_} => ro _)
    have ls := nodup_length_of_subset _ (join l r).tree.scope dl (fun p hp =>
      (SeparatorTree.mem_join_scope ..).mpr (Or.inl hp))
    have rs := nodup_length_of_subset _ (join l r).tree.scope dr (fun p hp =>
      (SeparatorTree.mem_join_scope ..).mpr (Or.inr hp))
    exact Nat.max_le.mpr ⟨bound,Nat.max_le.mpr ⟨Nat.le_trans lb ls,Nat.le_trans rb rs⟩⟩

/-- Whole-tree copies force every used identity onto both child ports. -/
theorem whole_width (d : Diagram n) (b : List CVLab.Point) (distinct : b.Nodup) :
    d.whole.tree.width b = max b.length d.tree.scope.length := by
  let port := childBoundary b d.tree.scope d.tree.scope
  have nd := d.tree.scope_nodup d.distinct
  have hi := width_le_scope d port (projected distinct nd _) (fun {_} => childBoundary_subset b _ _ _)
  have lo : d.tree.scope.length ≤ port.length :=
    nodup_length_of_subset _ _ nd (fun p h => mem_childBoundary.mpr ⟨h,Or.inr h⟩)
  have eq := Nat.le_antisymm hi (Nat.le_trans lo (d.tree.boundary_le_width port))
  change max b.length (max (d.tree.width port) (d.tree.width port)) = _
  rw [eq,Nat.max_self]

theorem whole_width_nil (d : Diagram n) : d.whole.tree.width [] = d.tree.scope.length := by
  rw [whole_width _ _ List.nodup_nil,List.length_nil,Nat.zero_max]

/-- Pairing preserves width for every duplicate-free boundary. -/
theorem paired_width (d : Diagram n) (b : List CVLab.Point) (distinct : b.Nodup) :
    d.paired.tree.width b = d.tree.width b := by
  induction d generalizing b with
  | empty | atom => exact whole_width _ b distinct
  | join l r left right =>
    simp only [paired,tree,SeparatorTree.width,paired_scope]
    rw [left _ (projected distinct (l.tree.scope_nodup l.distinct) _),
        right _ (projected distinct (r.tree.scope_nodup r.distinct) _)]

theorem paired_width_nil (d : Diagram n) : d.paired.tree.width [] = d.tree.width [] :=
  d.paired_width _ List.nodup_nil

theorem paired_width_pins (d : Diagram n) (pins : List (Fin n)) :
    d.paired.tree.width (d.paired.port pins) = d.tree.width (d.port pins) := by
  rw [paired_width _ _ (d.paired.port_distinct pins),port,paired_scope,← port]

/-- The i-th constraint uses three private, pairwise distinct identities. -/
def triple (i : Fin n) : Clause (3*n) :=
  ⟨⟨3*i.val,by omega⟩,⟨3*i.val+1,by omega⟩,⟨3*i.val+2,by omega⟩⟩

theorem triple_size (i : Fin n) : (sites (triple i)).length = 3 := by
  simp [sites,triple,regionUnion,addr,List.filter_cons]
  rw [if_neg (by omega),if_neg (by omega)]
  rfl

private theorem owner (i : Fin n) (p : CVLab.Point) (h : p ∈ sites (triple i)) :
    p.1.toNat / 3 = i.val := by
  rcases (mem_sites _ _).mp h with rfl | rfl | rfl <;> simp only [triple,addr,Int.toNat_ofNat] <;> omega

def rows : List (Fin n) → Diagram (3*n)
  | [] => .empty
  | i::rest => join (.atom (triple i)) (rows rest)

private theorem row_owner (ids : List (Fin n)) (p : CVLab.Point) (h : p ∈ (rows ids).tree.scope) :
    ∃ i ∈ ids, p.1.toNat / 3 = i.val := by
  induction ids with
  | nil => contradiction
  | cons i rest ih =>
    rcases (SeparatorTree.mem_join_scope ..).mp h with onHead | onTail
    · exact ⟨i,List.mem_cons_self,owner i p onHead⟩
    · obtain ⟨j,mem,eq⟩ := ih onTail
      exact ⟨j,List.mem_cons_of_mem _ mem,eq⟩

private theorem disjoint_length {α : Type} [DecidableEq α] {a b : List α}
    (apart : ∀ p ∈ a, p ∉ b) : (regionUnion a b).length = a.length+b.length := by
  have keep : (b.filter fun p => !a.contains p) = b := by
    apply List.filter_eq_self.mpr
    intro p h
    have out : p ∉ a := fun here => apart p here h
    simp [out]
  rw [regionUnion,keep,List.length_append]

theorem rows_size (ids : List (Fin n)) (distinct : ids.Nodup) :
    (rows ids).tree.scope.length = 3*ids.length ∧
    (rows ids).tree.width [] = (if ids = [] then 0 else 3) := by
  induction ids with
  | nil => exact ⟨rfl,rfl⟩
  | cons i rest ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
    obtain ⟨len,width⟩ := ih tail
    have apart : ∀ p ∈ (atom (triple i)).tree.scope, p ∉ (rows rest).tree.scope := by
      intro p a b
      obtain ⟨j,h,eq⟩ := row_owner rest p b
      exact fresh ((Fin.ext (eq.symm.trans (owner i p a))) ▸ h)
    rw [rows,tree,SeparatorTree.scope,disjoint_length apart,SeparatorTree.width_disjoint _ _ apart]
    simp only [tree,SeparatorTree.scope,SeparatorTree.width,leaf,triple_size,len,width,
      List.length_cons,List.length_nil,Nat.zero_max,List.cons_ne_nil,if_false]
    split <;> omega

def family (n : Nat) := rows (List.finRange n)

theorem family_counts (n : Nat) :
    (family n).paired.clauses.length = 2*n ∧ (family n).paired.tree.nodeCount = 4*n+3 := by
  have count (ids : List (Fin n)) :
      (rows ids).clauses.length = ids.length ∧ (rows ids).tree.nodeCount = 2*ids.length+1 := by
    induction ids with
    | nil => exact ⟨rfl,rfl⟩
    | cons i rest ih =>
      simp only [rows,tree,clauses,SeparatorTree.nodeCount,List.length_append,
        List.length_nil,List.length_cons,ih.1,ih.2]
      omega
  rw [(paired_perm _).length_eq,paired_nodes,whole,clauses,List.length_append,tree,SeparatorTree.nodeCount]
  simp only [family,(count _).1,(count _).2,List.length_finRange]
  omega

theorem family_scope (n : Nat) : (family n).tree.scope.length = 3*n := by
  simpa only [family,List.length_finRange] using (rows_size _ (finRange_distinct n)).1

theorem family_width (n : Nat) : (family n).tree.width [] ≤ 3 := by
  rw [family,(rows_size _ (finRange_distinct n)).2]
  split <;> decide

/-- A concrete common decision assignment for all occurrences. -/
def chooseFirst (i : Fin (3*n)) : Bool := decide (i.val % 3 = 0)

theorem rows_sat (ids : List (Fin n)) : Satisfies (rows ids).clauses chooseFirst := by
  induction ids with
  | nil => simp [rows,clauses,Satisfies]
  | cons i rest ih =>
    have hit : (triple i).TrueAt chooseFirst := by
      simp only [Clause.TrueAt,triple,chooseFirst,
        show 3*i.val % 3 = 0 by omega,show (3*i.val+1)%3 = 1 by omega,
        show (3*i.val+2)%3 = 2 by omega]
      decide
    simp only [rows,clauses,List.singleton_append]
    exact fun c h => (List.mem_cons.mp h).elim (fun eq => eq.symm ▸ hit) (ih c)

theorem family_sat (n : Nat) : Satisfies (family n).clauses chooseFirst := rows_sat _

theorem family_gap (k : Nat) :
    (family (k+1)).paired.tree.width [] = 3 ∧
      (family (k+1)).whole.tree.width [] = 3+3*k := by
  rw [paired_width_nil,whole_width_nil,family_scope]
  refine ⟨?_,by omega⟩
  rw [family,(rows_size _ (finRange_distinct _)).2]
  simp [List.finRange_succ]

/-- Both evaluation orders admit exactly the same physical witness
    built from one bit per identity. -/
theorem family_joint {z : Nat} (zero : Universal.RightZero z) (len : Universal.locate z = 8)
    (n : Nat) :
    let d := family n
    let x := inputs z (chooseFirst (n := n))
    Joint (d.paired.clauses.map Clause.request) (fun _ => z) x ∧
      Joint (d.whole.clauses.map Clause.request) (fun _ => z) x := by
  dsimp only
  rw [regroup_joint,and_self]
  exact (verify_iff _ _ _).mp ((verify_exact zero len _ _).mpr
    ((whole_sat _ _).mpr (family_sat n)))

/-- Arbitrarily large additive gap at equal node count, for permutations
    of the same multiset of satisfiable physical requests. -/
theorem unbounded_gap (k : Nat) :
    ∃ n, ∃ a b : Diagram n, a.clauses.Perm b.clauses ∧
      a.tree.scope = b.tree.scope ∧ a.tree.nodeCount = b.tree.nodeCount ∧
      a.tree.width [] = 3 ∧ b.tree.width [] = 3+3*k ∧
      ∃ z, ∃ x : Fin n → Input,
        Joint (a.clauses.map Clause.request) (fun _ => z) x ∧
        Joint (b.clauses.map Clause.request) (fun _ => z) x := by
  let d := family (k+1)
  obtain ⟨z,zero,len⟩ := Universal.rightZero_eight
  exact ⟨_,d.paired,d.whole,d.paired_perm,d.paired_scope.trans d.whole_scope.symm,
    d.paired_nodes,(family_gap k).1,(family_gap k).2,z,_,family_joint zero len (k+1)⟩

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Diagram
