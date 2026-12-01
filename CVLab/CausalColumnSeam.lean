import CVLab.ContiguousSeamCode

namespace CVLab.CausalColumnSeam

/-- The two outputs are at distance `delay+1` from the shared column,
    and are observed after `delay+1` steps. -/
abbrev Port (height delay : Nat) := ContiguousSeam.Port (height+2*delay)

def signal {height delay : Nat} (p : Port height delay) (y : Int) : Bool :=
  ContiguousSeam.signal p (y+(delay : Int))

private def seed (line : Int → Bool) (inside : Config) : Config :=
  selectSites (fun p => decide (p.1 < 0)) (fun p => line p.2) inside

def readout (rule : Rule) (delay : Nat) (line : Int → Bool) (inside : Config) (y : Int) : Bool :=
  evolve rule (delay+1) (seed line inside) (delay,y)

def bankAccepts (rule : Rule) (delay : Nat) {height : Nat} (bank : ContiguousSeam.Bank height)
    (port : Port height delay) : Prop :=
  ∀ q ∈ bank.observations, readout rule delay (signal (height := height) (delay := delay) port)
    bank.exterior q.1.val = q.2

theorem bank_code_iff (rule : Rule) (delay : Nat) {height : Nat} {Code : Type}
    (encode : Port height delay → Code) :
    ExactCutCode (bankAccepts rule delay) (bankAccepts rule delay) encode ↔
    ∀ a b, encode a = encode b → ∀ outside (i : Fin height),
      readout rule delay (signal (height := height) (delay := delay) a) outside i.val =
      readout rule delay (signal (height := height) (delay := delay) b) outside i.val := by
  constructor
  · intro exact a b same outside row
    let expectedA := readout rule delay (signal (height := height) (delay := delay) a) outside row.val
    let expectedB := readout rule delay (signal (height := height) (delay := delay) b) outside row.val
    let l : ContiguousSeam.Bank height := ⟨outside,[(row,expectedA)]⟩
    let r : ContiguousSeam.Bank height := ⟨outside,[(row,expectedB)]⟩
    have left : bankAccepts rule delay l a := by simp [bankAccepts,l,expectedA]
    have right : bankAccepts rule delay r b := by simp [bankAccepts,r,expectedB]
    obtain ⟨p,fitL,fitR⟩ := (exact l r).mp ⟨a,b,left,right,same⟩
    exact (fitL _ List.mem_cons_self).symm.trans (fitR _ List.mem_cons_self)
  · intro preserve l r
    constructor
    · rintro ⟨a,b,left,right,same⟩
      exact ⟨a,left,fun q member => (preserve a b same r.exterior q.1).trans (right q member)⟩
    · rintro ⟨p,left,right⟩
      exact ⟨p,p,left,right,rfl⟩

private theorem cell_inside (rule : Rule) (line other : Int → Bool) (inside : Config)
    (p : Point) (far : 1 ≤ p.1) :
    step rule (seed line inside) p = step rule (seed other inside) p := by
  apply step_local rule
  intro q close
  have positive : ¬ q.1 < 0 := by omega
  simp [seed,selectSites,positive]

/-- At every positive horizon all influence at the earliest possible
    distance enters through the first-step three-neighbor counts. -/
theorem readout_counts (rule : Rule) (delay : Nat) (line other : Int → Bool)
    (inside : Config) (y : Int)
    (same : ∀ z, y-(delay : Int) ≤ z → z ≤ y+(delay : Int) →
      tripleCount (line (z-1)) (line z) (line (z+1)) =
      tripleCount (other (z-1)) (other z) (other (z+1))) :
    readout rule delay line inside y = readout rule delay other inside y := by
  unfold readout
  rw [show delay+1 = 1+delay by omega,evolve_add,evolve_add]
  apply evolve_local rule delay
  intro p close
  rcases p with ⟨x,z⟩
  by_cases edge : x = 0
  · subst x
    change seamReadout rule line inside z = seamReadout rule other inside z
    rw [seamReadout_formula,seamReadout_formula,same z (by omega) (by omega)]
  · exact cell_inside rule line other inside (x,z) (by omega)

theorem signature_at {height delay : Nat} (word : Port height delay) (i : Fin (height+2*delay)) :
    let y := (i.val : Int)-(delay : Int)
    tripleCount (signal (height := height) (delay := delay) word (y-1)) (signal (height := height) (delay := delay) word y)
      (signal (height := height) (delay := delay) word (y+1)) = ContiguousSeam.signature word i := by
  dsimp only [signal]
  rw [show (i.val : Int)-(delay : Int)-1+(delay : Int) = (i.val : Int)-1 by omega,
    show (i.val : Int)-(delay : Int)+(delay : Int) = (i.val : Int) by omega,
    show (i.val : Int)-(delay : Int)+1+(delay : Int) = (i.val : Int)+1 by omega]
  unfold ContiguousSeam.signal ContiguousSeam.signature
  rw [if_pos (by omega),if_pos (by omega),if_pos (by omega)]
  rw [show (i.val : Int)-1+1 = (i.val : Int) by omega,
    show (i.val : Int)+1+1 = ((i.val+2 : Nat) : Int) by omega]
  simp only [Int.toNat_ofNat,Int.toNat_ofNat_add_one]

theorem code_of_signatures (rule : Rule) (delay : Nat) {height : Nat} {Code : Type}
    (encode : Port height delay → Code)
    (agrees : ∀ a b, encode a = encode b → ∀ i, ContiguousSeam.signature a i = ContiguousSeam.signature b i) :
    ExactCutCode (bankAccepts rule delay) (bankAccepts rule delay) encode := by
  apply (bank_code_iff rule delay _).mpr
  intro a b same inside row
  apply readout_counts
  intro y lo hi
  have nonnegative : 0 ≤ y+(delay : Int) := by omega
  have maxRow := row.isLt
  let index : Fin (height+2*delay) := ⟨(y+(delay : Int)).toNat,by omega⟩
  have place : (index.val : Int)-(delay : Int) = y := by
    dsimp [index]
    rw [Int.toNat_of_nonneg nonnegative]
    omega
  have left := signature_at a index
  have right := signature_at b index
  simp only [place] at left right
  exact left.trans ((agrees a b same index).trans right.symm)

theorem physical_code (rule : Rule) (height delay : Nat) :
    ExactCutCode (bankAccepts rule delay (height := height)) (bankAccepts rule delay) ContiguousSeam.toCode :=
  code_of_signatures rule delay _ (fun _ _ same i => congrArg (fun p => ContiguousSeam.signature p i)
    (congrArg BitVec.ofFin same))

/-- Banks sharing a column can use one common representative of the
    count signature, even when each bank has its own rule and observations. -/
theorem shared_signature {Index : Type} (delay : Nat) {height : Nat}
    (banks : Index → ContiguousSeam.Bank height) (rules : Index → Rule) :
    (∃ witness : Port height delay, ∀ i, ∃ p : Port height delay,
      ContiguousSeam.signature p = ContiguousSeam.signature witness ∧
      bankAccepts (rules i) delay (banks i) p) ↔
    ∃ witness : Port height delay, ∀ i, bankAccepts (rules i) delay (banks i) witness := by
  constructor
  · rintro ⟨witness,localFits⟩
    refine ⟨witness,?_⟩
    intro i q listed
    obtain ⟨p,same,fits⟩ := localFits i
    have exact := code_of_signatures (rules i) delay (height := height) ContiguousSeam.signature
      (fun _ _ equal j => congrFun equal j)
    have agree := (bank_code_iff (rules i) delay _).mp exact p witness same
    exact (agree (banks i).exterior q.1).symm.trans (fits q listed)
  · rintro ⟨witness,fits⟩
    exact ⟨witness,fun i => ⟨witness,rfl,fits i⟩⟩

/-- The two banks' initial dependency regions meet exactly on the port. -/
theorem physical_contact (height delay : Nat) (positive : 0 < height) (p : Point) :
    ((∃ i : Fin height, within (delay+1) (-((delay : Int)+1),i.val) p) ∧
      (∃ i : Fin height, within (delay+1) ((delay : Int)+1,i.val) p)) ↔
        p.1 = 0 ∧ -((delay : Int)+1) ≤ p.2 ∧ p.2 < (height : Int)+(delay : Int)+1 := by
  constructor
  · rintro ⟨⟨i,left⟩,⟨j,right⟩⟩
    have row := i.isLt
    omega
  · rintro ⟨same,lo,hi⟩
    let y := RectangularCausalCut.clamp height p.2
    have inside := RectangularCausalCut.clamp_near height positive (delay+1) p.2 (by omega) (by omega)
    change 0 ≤ y ∧ y < (height : Int) ∧ y-((delay+1 : Nat) : Int) ≤ p.2 ∧
      p.2 ≤ y+((delay+1 : Nat) : Int) at inside
    let i : Fin height := ⟨y.toNat,(Int.toNat_lt inside.1).mpr inside.2.1⟩
    have center : (i.val : Int) = y := Int.toNat_of_nonneg inside.1
    exact ⟨⟨i,by omega⟩,⟨i,by omega⟩⟩

private theorem east_exact (rule : Rule) (delay : Nat) (line : Int → Bool) (west east : Config) (y : Int) :
    evolve rule (delay+1) (ContiguousSeam.paste line west east) ((delay : Int)+1,y) =
      readout rule delay line east y := by
  let base := seed line east
  have shifted := congrFun (evolve_shift rule (delay+1) base (1,0)) ((delay : Int)+1,y)
  have point : sub ((delay : Int)+1,y) (1,0) = ((delay : Int),y) := by simp [sub]
  change evolve rule (delay+1) (shift (1,0) base) ((delay : Int)+1,y) =
    evolve rule (delay+1) base (sub ((delay : Int)+1,y) (1,0)) at shifted
  rw [point] at shifted
  change _ = readout rule delay line east y at shifted
  rw [← shifted]
  apply evolve_local rule (delay+1)
  intro q nearby
  have nonneg : ¬ q.1 < 0 := by omega
  by_cases positive : 0 < q.1
  · have next : ¬ q.1-1 < 0 := by omega
    simp [ContiguousSeam.paste,base,seed,shift,sub,selectSites,nonneg,positive,next]
  · have zero : q.1 = 0 := by omega
    simp [ContiguousSeam.paste,base,seed,shift,sub,selectSites,zero]

private theorem evolve_mirror (rule : Rule) (time : Nat) (state : Config) :
    evolve rule time (state ∘ mirrorX 0) = evolve rule time state ∘ mirrorX 0 := by
  induction time with
  | zero => rfl
  | succ t ih =>
    funext p
    simp only [evolve,ih,Function.comp_apply]
    exact step_mirrorX ..

private theorem mirror_paste (line : Int → Bool) (west east : Config) :
    ContiguousSeam.paste line west east ∘ mirrorX 0 = ContiguousSeam.paste line east west := by
  funext p
  rcases p with ⟨x,y⟩
  by_cases neg : x < 0
  · have pos : 0 < -x := by omega
    simp [ContiguousSeam.paste,mirrorX,neg,pos,show ¬ -x < 0 by omega]
  · by_cases pos : 0 < x
    · have neg' : -x < 0 := by omega
      simp [ContiguousSeam.paste,mirrorX,neg,pos,neg']
    · have zero : x = 0 := by omega
      simp [ContiguousSeam.paste,mirrorX,zero]

private theorem west_exact (rule : Rule) (delay : Nat) (line : Int → Bool) (west east : Config) (y : Int) :
    evolve rule (delay+1) (ContiguousSeam.paste line west east) (-((delay : Int)+1),y) =
      readout rule delay line west y := by
  have sym := congrFun (evolve_mirror rule (delay+1) (ContiguousSeam.paste line west east)) ((delay : Int)+1,y)
  rw [mirror_paste] at sym
  have pos : mirrorX 0 ((delay : Int)+1,y) = (-((delay : Int)+1),y) := by simp [mirrorX]
  simp only [Function.comp_apply,pos] at sym
  exact sym.symm.trans (east_exact rule delay line east west y)

theorem readout_local (rule : Rule) (delay : Nat) (line other : Int → Bool) (inside : Config) (y : Int)
    (same : ∀ z, y-((delay+1 : Nat) : Int) ≤ z → z ≤ y+((delay+1 : Nat) : Int) → line z = other z) :
    readout rule delay line inside y = readout rule delay other inside y := by
  apply evolve_local rule (delay+1)
  intro p close
  by_cases edge : p.1 < 0
  · simp only [seed,selectSites,decide_eq_true_eq,if_pos edge]
    exact same p.2 (by omega) (by omega)
  · simp [seed,selectSites,edge]

theorem planar_banks_exact (rule : Rule) (delay : Nat) {height : Nat} (l r : ContiguousSeam.Bank height) :
    SharedPort (bankAccepts rule delay) (bankAccepts rule delay) l r ↔ ∃ line : Int → Bool,
      (∀ q ∈ l.observations, evolve rule (delay+1) (ContiguousSeam.paste line l.exterior r.exterior)
        (-((delay : Int)+1),q.1.val) = q.2) ∧
      (∀ q ∈ r.observations, evolve rule (delay+1) (ContiguousSeam.paste line l.exterior r.exterior)
        ((delay : Int)+1,q.1.val) = q.2) := by
  constructor
  · rintro ⟨p,left,right⟩
    exact ⟨signal (height := height) (delay := delay) p,
      fun q member => (west_exact ..).trans (left q member),
      fun q member => (east_exact ..).trans (right q member)⟩
  · rintro ⟨line,left,right⟩
    let p : Port height delay := ContiguousSeam.readPort (height+2*delay) (fun y => line (y-(delay : Int)))
    have same (inside : Config) (i : Fin height) :
        readout rule delay (signal (height := height) (delay := delay) p) inside i.val =
          readout rule delay line inside i.val := by
      apply readout_local
      intro z lo hi
      have iFits := i.isLt
      have ok := ContiguousSeam.readPort_agrees (height+2*delay) (fun y => line (y-(delay : Int))) (z+(delay : Int))
        (by omega) (by omega)
      simpa [signal,p] using ok
    refine ⟨p,?_,?_⟩
    · intro q listed
      have yes := left q listed
      rw [west_exact] at yes
      exact (same l.exterior q.1).trans yes
    · intro q listed
      have yes := right q listed
      rw [east_exact] at yes
      exact (same r.exterior q.1).trans yes

theorem readout_shift (rule : Rule) (delay : Nat) (line : Int → Bool) (inside : Config) (y : Int) :
    readout rule delay line (shift (0,y) inside) y =
      readout rule delay (fun j => line (j+y)) inside 0 := by
  let start := seed (fun j => line (j+y)) inside
  have initial : seed line (shift (0,y) inside) = shift (0,y) start := by
    funext p
    simp [seed,start,selectSites,shift,sub]
  unfold readout
  rw [initial,evolve_shift]
  simp [shift,sub,start]

/-- The relevant fragment of a shared column for one output row. -/
def rowPort {height : Nat} (delay : Nat) (port : Port height delay) (row : Fin height) : Port 1 delay :=
  port.extractLsb' row.val (1+2*delay+2)

private theorem rowPort_reads {height : Nat} (delay : Nat) (port : Port height delay) (row : Fin height)
    (y : Int) (lo : -((delay+1 : Nat) : Int) ≤ y) (hi : y ≤ ((delay+1 : Nat) : Int)) :
    signal (height := height) (delay := delay) port (y+(row.val : Int)) =
      signal (height := 1) (delay := delay) (rowPort delay port row) y := by
  have floor₁ : -1 ≤ y+(row.val : Int)+(delay : Int) := by omega
  have floor₂ : -1 ≤ y+(delay : Int) := by omega
  simp only [signal,ContiguousSeam.signal,if_pos floor₁,if_pos floor₂]
  rw [show y+(row.val : Int)+(delay : Int)+1 = (row.val : Int)+(y+(delay : Int)+1) by omega,
    rowPort,BitVec.getLsbD_extractLsb']
  have fits : (y+(delay : Int)+1).toNat < 2+(1+2*delay) := by omega
  have offset : (y+(delay : Int)+1).toNat + row.val = ((row.val : Int)+(y+(delay : Int)+1)).toNat := by omega
  simp only [fits,decide_true,Bool.true_and,← offset,Nat.add_comm]

theorem observe_rowPort {height : Nat} (rule : Rule) (delay : Nat) (port : Port height delay)
    (row : Fin height) (probe : Config) :
    readout rule delay (signal (height := height) (delay := delay) port)
      (shift (0,row.val) probe) row.val =
      readout rule delay (signal (height := 1) (delay := delay) (rowPort delay port row)) probe 0 := by
  rw [readout_shift]
  apply readout_local
  intro y lo hi
  exact rowPort_reads delay port row y (by omega) (by omega)

private def rowIndex {height delay : Nat} (row : Fin height) (offset : Fin (1+2*delay)) :
    Fin (height+2*delay) :=
  ⟨row.val+offset.val,by have h := row.isLt; have d := offset.isLt; omega⟩

private theorem rowPort_signature {height : Nat} (delay : Nat) (port : Port height delay) (row : Fin height)
    (j : Fin (1+2*delay)) :
    ContiguousSeam.signature (rowPort delay port row) j = ContiguousSeam.signature port (rowIndex row j) := by
  have bound := j.isLt
  simp only [ContiguousSeam.signature,rowPort,rowIndex,Fin.val_mk,BitVec.getLsbD_extractLsb',
    decide_eq_true (by omega : j.val < 1+(2*delay+2)),decide_eq_true (by omega : j.val+1 < 1+(2*delay+2)),
    decide_eq_true (by omega : j.val+2 < 1+(2*delay+2)),Bool.true_and,Nat.add_assoc]

private theorem rowIndex_onto {height delay : Nat} (positive : 0 < height) (i : Fin (height+2*delay)) :
    ∃ row : Fin height, ∃ offset : Fin (1+2*delay), rowIndex row offset = i := by
  have limit := i.isLt
  by_cases same : i.val < height
  · refine ⟨⟨i.val,same⟩,⟨0,by omega⟩,Fin.ext ?_⟩
    simp [rowIndex]
  · refine ⟨⟨height-1,by omega⟩,⟨i.val-(height-1),by omega⟩,Fin.ext ?_⟩
    simp only [rowIndex,Fin.val_mk]
    omega

/-- A separating family for one output row lifts to arbitrary heights by translation. -/
theorem exact_of_row_separation (rule : Rule) (delay : Nat)
    (separates : ∀ a b : Port 1 delay,
      (∀ probe, readout rule delay (signal (height := 1) (delay := delay) a) probe 0 =
        readout rule delay (signal (height := 1) (delay := delay) b) probe 0) →
      ∀ j, ContiguousSeam.signature a j = ContiguousSeam.signature b j)
    {height : Nat} (positive : 0 < height) {Code : Type} (encode : Port height delay → Code) :
    ExactCutCode (bankAccepts rule delay) (bankAccepts rule delay) encode ↔
      ∀ a b, encode a = encode b → ∀ i, ContiguousSeam.signature a i = ContiguousSeam.signature b i := by
  constructor
  · intro exact a b shared i
    have preserved := (bank_code_iff rule delay _).mp exact a b shared
    obtain ⟨row,j,rfl⟩ := rowIndex_onto positive i
    rw [← rowPort_signature,← rowPort_signature]
    apply separates
    intro probe
    rw [← observe_rowPort,← observe_rowPort]
    exact preserved _ _
  · exact code_of_signatures rule delay encode

end CVLab.CausalColumnSeam
