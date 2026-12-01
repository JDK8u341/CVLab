import CVLab.ConditionalRanks

namespace CVLab.CausalColumnSeam.ConditionalRanks

def words (base : Nat) : (cells : Nat) → List (State base cells)
  | 0 => [Fin.elim0]
  | cells+1 => (List.finRange base).flatMap fun tag => (words base cells).map (Fin.cases tag)

theorem mem_words (p : State base cells) : p ∈ words base cells := by
  induction cells with
  | zero =>
    apply List.mem_singleton.mpr
    funext i
    exact Fin.elim0 i
  | succ cells previous =>
    apply List.mem_flatMap.mpr
    refine ⟨p 0,mem_finRange _,List.mem_map.mpr ⟨fun j => p j.succ,previous _,?_⟩⟩
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

def hasScore (scores : Envelope base cells cap dim) : Bool :=
  (words base cells).any fun p => 0 < lookup scores p (fun _ => 1)

def frame (target : State base cells) (tag : Fin base) : State base (cells+1) := Fin.cases tag target

def sliding (base cells : Nat) : Geometry base cells where
  prior := fun target tag j => frame target tag j.castSucc

def boundary (rows : Nat → Fin base) (cells i : Nat) : State base cells := fun j => rows (i+j.val)

theorem frame_reads (rows : Nat → Fin base) (cells i : Nat) :
    frame (boundary rows cells (i+1)) (rows i) = boundary rows (cells+1) i := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · rfl
  · change rows (i+1+k.val) = rows (i+(k.val+1))
    congr 1
    omega

theorem prior_reads (rows : Nat → Fin base) (cells i : Nat) :
    (sliding base cells).prior (boundary rows cells (i+1)) (rows i) = boundary rows cells i := by
  funext j
  change frame (boundary rows cells (i+1)) (rows i) j.castSucc = _
  rw [frame_reads]
  rfl

def streamGate (script : Script base cells dim) (rows : Nat → Fin base) (i : Nat) : Gates dim :=
  script i (boundary rows cells (i+1)) (rows i)

def run (script : Script base cells dim) (rows : Nat → Fin base) : Nat → Thresholds dim × Nat
  | 0 => (fun _ => 1,1)
  | i+1 =>
    let gates := streamGate script rows i
    let previous := run script rows i
    (fun j => (gates.1 j).advance i (previous.1 j),gates.2.advance i previous.2)

theorem run_congr (script : Script base cells dim) (rows other : Nat → Fin base) (n : Nat)
    (same : ∀ j, j < n+cells → rows j = other j) : run script rows n = run script other n := by
  induction n with
  | zero => rfl
  | succ n previous =>
    have state : boundary rows cells (n+1) = boundary other cells (n+1) := by
      funext j
      exact same _ (by have bound := j.isLt; omega)
    have tag : rows n = other n := same _ (by omega)
    simp only [run,streamGate,state,tag,previous (fun j fits => same j (by omega))]

private theorem extend (rows : Nat → Fin base) (i : Nat) (target : State base cells) (tag : Fin base)
    (before : boundary rows cells i = (sliding base cells).prior target tag) :
    ∃ following, (∀ j, j < i+cells → following j = rows j) ∧
      boundary following cells (i+1) = target ∧ following i = tag := by
  let written := frame target tag (Fin.last cells)
  let following (j : Nat) := if j = i+cells then written else rows j
  have same (j : Nat) (earlier : j < i+cells) : following j = rows j := if_neg (by omega)
  have fixed : boundary following (cells+1) i = frame target tag := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · change following (i+cells) = written
      exact if_pos rfl
    · have last := k.isLt
      change following (i+k.val) = _
      rw [same _ (by omega)]
      exact congrFun before k
  refine ⟨following,same,?_,?_⟩
  · funext j
    have atNext := congrFun fixed j.succ
    change following (i+(j.val+1)) = target j at atNext
    change following (i+1+j.val) = target j
    rwa [show i+1+j.val = i+(j.val+1) by omega]
  · exact congrFun fixed 0

theorem walk_run (script : Script base cells dim) (rows : Nat → Fin base) (n : Nat) :
    Walk (sliding base cells) script n (boundary rows cells n) (run script rows n).1 (run script rows n).2 := by
  induction n with
  | zero => exact .start _
  | succ n previous =>
    exact .step (tag := rows n) (prior_reads rows cells n ▸ previous)

theorem walk_realized (script : Script base cells dim) (default : Fin base)
    (seen : Walk (sliding base cells) script n target early late) :
    ∃ rows : Nat → Fin base, boundary rows cells n = target ∧ run script rows n = (early,late) := by
  induction seen with
  | start target =>
    let rows (j : Nat) := if fits : j < cells then target ⟨j,fits⟩ else default
    refine ⟨rows,?_,rfl⟩
    funext j
    change rows (0+j.val) = target j
    have size := j.isLt
    simp only [rows,Nat.zero_add,dif_pos size]
  | @step i target tag early late previous earlier =>
    obtain ⟨rows,state,ranks⟩ := earlier
    obtain ⟨following,same,atTarget,head⟩ := extend rows i target tag state
    refine ⟨following,atTarget,?_⟩
    rw [run,run_congr _ _ _ _ same,ranks]
    simp only [streamGate,atTarget,head]

theorem hasScore_exact (script : Script base cells dim) (default : Fin base) (n cap : Nat) (room : n+1 < cap) :
    hasScore (scan (sliding base cells) script cap n) = true ↔
      ∃ rows : Nat → Fin base, (∀ j, 0 < (run script rows n).1 j) ∧ 0 < (run script rows n).2 := by
  simp only [hasScore,List.any_eq_true,mem_words,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨target,good⟩
    obtain ⟨early,late,path,live,last⟩ := (scan_exact _ _ _ _ room target (fun _ => 1) 1 (by decide)).mp good
    obtain ⟨rows,_,ranks⟩ := walk_realized script default path
    exact ⟨rows,by rw [ranks]; exact ⟨fun j => (live j).1,last⟩⟩
  · rintro ⟨rows,live,last⟩
    exact ⟨_,(scan_exact _ _ _ _ room _ (fun _ => 1) 1 (by decide)).mpr
      ⟨_,_,walk_run script rows n,fun j => ⟨live j,live j⟩,last⟩⟩

end CVLab.CausalColumnSeam.ConditionalRanks
