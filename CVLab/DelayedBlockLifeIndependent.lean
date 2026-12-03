import CVLab.DelayedBlockNamedMotifs

namespace CVLab.DelayedBlocks.Dense.Named.LifeIndependent

open IndependentEncoding (glyphOf Independent)
open Motifs (Piece)

abbrev Edges (n : Nat) := Array (Fin n × Fin n)

variable {n m : Nat}

def vertex (m : Nat) (i : Fin n) : Fin (n+m) := i.castAdd m
def auxiliary (n : Nat) (i : Fin m) : Fin (n+m) := i.natAdd n

def pieces (es : Edges n) : Array (Piece (n+es.size)) :=
  ((Array.ofFn fun j : Fin es.size => .east (auxiliary n j) (vertex es.size (es[j.val]).1)) ++
   (Array.ofFn fun j : Fin es.size => .north (vertex es.size (es[j.val]).2) (auxiliary n j))) ++
   (Array.ofFn fun i : Fin n => .solo (vertex es.size i))

private theorem mem_ofFn {f : Fin n → α} (a : α) :
    a ∈ Array.ofFn f ↔ ∃ i : Fin n, f i = a := by
  rw [Array.mem_iff_getElem]
  constructor
  · rintro ⟨i,h,atIndex⟩
    rw [Array.getElem_ofFn] at atIndex
    exact ⟨⟨i,by simpa using h⟩,atIndex⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i.val,by simp,Array.getElem_ofFn _⟩

private theorem east_piece (es : Edges n) (a b : Fin (n+es.size)) :
    Piece.east a b ∈ pieces es ↔
      ∃ j : Fin es.size, a = auxiliary n j ∧ b = vertex es.size (es[j.val]).1 := by
  simp only [pieces,Array.mem_append,mem_ofFn,Piece.east.injEq,reduceCtorEq,exists_false,or_false]
  exact ⟨fun ⟨j,h,k⟩ => ⟨j,h.symm,k.symm⟩,fun ⟨j,h,k⟩ => ⟨j,h.symm,k.symm⟩⟩

private theorem north_piece (es : Edges n) (a b : Fin (n+es.size)) :
    Piece.north a b ∈ pieces es ↔
      ∃ j : Fin es.size, a = vertex es.size (es[j.val]).2 ∧ b = auxiliary n j := by
  simp only [pieces,Array.mem_append,mem_ofFn,Piece.north.injEq,reduceCtorEq,exists_false,false_or,or_false]
  exact ⟨fun ⟨j,h,k⟩ => ⟨j,h.symm,k.symm⟩,fun ⟨j,h,k⟩ => ⟨j,h.symm,k.symm⟩⟩

def vertexMask : Mask := ⟨true,false,false,true⟩
def auxiliaryMask : Mask := ⟨false,true,true,false⟩

def embed (es : Edges n) : Problem (n+es.size) :=
  ⟨Motifs.placements (pieces es),
   (List.finRange n).map (fun i => (vertex es.size i,vertexMask)) ++
   (List.finRange es.size).map (fun j => (auxiliary n j,auxiliaryMask))⟩

def Values (es : Edges n) := Fin (n+es.size) → Glyph

theorem pins_exact (es : Edges n) (pick : Values es) :
    (embed es).PinsHold pick ↔
    (∀ i, pick (vertex es.size i) = Glyph.blank ∨ pick (vertex es.size i) = both) ∧
    (∀ j, pick (auxiliary n j) = low ∨ pick (auxiliary n j) = up) := by
  have left (g : Glyph) : vertexMask.allows g = true ↔ g = Glyph.blank ∨ g = both := by
    rcases g with ⟨a,b⟩
    cases a <;> cases b <;> decide
  have right (g : Glyph) : auxiliaryMask.allows g = true ↔ g = low ∨ g = up := by
    rcases g with ⟨a,b⟩
    cases a <;> cases b <;> decide
  constructor
  · intro safe
    exact ⟨fun i => (left _).mp (safe _ (List.mem_append_left _ (List.mem_map_of_mem (mem_finRange i)))),
      fun j => (right _).mp (safe _ (List.mem_append_right _ (List.mem_map_of_mem (mem_finRange j))))⟩
  · rintro ⟨primaries,helpers⟩ slot listed
    rcases List.mem_append.mp listed with listA|listB
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp listA
      exact (left _).mpr (primaries i)
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp listB
      exact (right _).mpr (helpers j)

theorem seams_exact (es : Edges n) (pick : Values es) :
    (embed es).PinsHold pick ∧ Legal false ((embed es).glyphs pick) ↔
    ((embed es).PinsHold pick) ∧
    ∀ j : Fin es.size,
      horizontal false (pick (auxiliary n j)) (pick (vertex es.size (es[j.val]).1)) = true ∧
      vertical false (pick (vertex es.size (es[j.val]).2)) (pick (auxiliary n j)) = true := by
  rw [← Problem.compile_exact]
  have east (a b : Fin (n+es.size)) := Motifs.east_exact (pieces es) a b
  have north (a b : Fin (n+es.size)) := Motifs.north_exact (pieces es) a b
  constructor
  · intro valid
    refine ⟨((embed es).compile_exact false pick).mp valid |>.1,fun j => ?_⟩
    have h := (east (auxiliary n j) (vertex es.size (es[j.val]).1)).mpr ((east_piece es ..).mpr ⟨j,rfl,rfl⟩)
    have v := (north (vertex es.size (es[j.val]).2) (auxiliary n j)).mpr ((north_piece es ..).mpr ⟨j,rfl,rfl⟩)
    exact ⟨valid.2.1 _ h,valid.2.2 _ v⟩
  · rintro ⟨pinned,ok⟩
    have blank (g : Glyph) : horizontal false Glyph.blank g = true ∧ horizontal false g Glyph.blank = true ∧
        vertical false Glyph.blank g = true ∧ vertical false g Glyph.blank = true := by
      rcases g with ⟨a,b⟩
      cases a <;> cases b <;> decide
    have h := Placement.edges_exact (embed es).placements (fun b => (b.1,b.2+1)) (horizontal false) pick
      (fun g => (blank g).1) (fun g => (blank g).2.1)
    have v := Placement.edges_exact (embed es).placements (fun b => (b.1+1,b.2)) (vertical false) pick
      (fun g => (blank g).2.2.1) (fun g => (blank g).2.2.2)
    refine ((embed es).compile_exact false pick).mpr ⟨pinned,fun j i => ⟨h.mp ?_ (j,i),v.mp ?_ (j,i)⟩⟩
    · rintro ⟨a,b⟩ listed
      obtain ⟨j,rfl,rfl⟩ := (east_piece es a b).mp ((east a b).mp listed)
      exact (ok j).1
    · rintro ⟨a,b⟩ listed
      obtain ⟨j,rfl,rfl⟩ := (north_piece es a b).mp ((north a b).mp listed)
      exact (ok j).2

def Free (es : Edges n) (bits : Fin n → Bool) (j : Fin es.size) : Prop :=
  bits (es[j.val]).1 = false ∧ bits (es[j.val]).2 = false

instance (es : Edges n) (bits : Fin n → Bool) (j : Fin es.size) : Decidable (Free es bits j) :=
  inferInstanceAs (Decidable (_ = false ∧ _ = false))

abbrev FreeName (es : Edges n) (bits : Fin n → Bool) := {j : Fin es.size // Free es bits j}

def extend (es : Edges n) (bits : Fin n → Bool) (payload : FreeName es bits → Bool) : Values es :=
  Fin.addCases (fun i => glyphOf (bits i)) fun j =>
    if free : Free es bits j then (if payload ⟨j,free⟩ then up else low)
    else if bits (es[j.val]).1 then low else up

theorem extend_vertex (es : Edges n) (bits : Fin n → Bool) (payload : FreeName es bits → Bool)
    (i : Fin n) : extend es bits payload (vertex es.size i) = glyphOf (bits i) := Fin.addCases_left i

theorem extend_auxiliary (es : Edges n) (bits : Fin n → Bool) (payload : FreeName es bits → Bool)
    (j : Fin es.size) : extend es bits payload (auxiliary n j) =
    (if free : Free es bits j then (if payload ⟨j,free⟩ then up else low)
     else if bits (es[j.val]).1 then low else up) := Fin.addCases_right j

def auxiliaryGlyph (parent child ticket : Bool) : Glyph :=
  if parent then Named.low else if child || ticket then Named.up else Named.low

theorem extend_auxiliaryGlyph (es : LifeIndependent.Edges n) (bits : Fin n → Bool)
    (marks : Fin es.size → Bool) (j : Fin es.size) :
    LifeIndependent.extend es bits (fun key => marks key.val) (LifeIndependent.auxiliary n j) =
      auxiliaryGlyph (bits es[j.val].1) (bits es[j.val].2) (marks j) := by
  rw [LifeIndependent.extend_auxiliary]
  by_cases free : LifeIndependent.Free es bits j
  · rw [dif_pos free]
    rcases free with ⟨left,right⟩
    simp [auxiliaryGlyph,left,right]
  · rw [dif_neg free]
    cases h : bits es[j.val].1
    · have child : bits es[j.val].2 = true := by
        cases c : bits es[j.val].2
        · exact False.elim (free ⟨h,c⟩)
        · rfl
      simp [auxiliaryGlyph,h,child]
    · simp [auxiliaryGlyph,h]

def decodeFree (es : Edges n) (bits : Fin n → Bool) (pick : Values es) (j : FreeName es bits) : Bool :=
  (pick (auxiliary n j.val)).above

theorem decodeFree_extend (es : Edges n) (bits : Fin n → Bool) (payload : FreeName es bits → Bool) :
    decodeFree es bits (extend es bits payload) = payload := by
  funext j
  unfold decodeFree
  rw [extend_auxiliary,dif_pos j.property]
  cases payload j <;> rfl

theorem extend_valid (es : Edges n) (bits : Fin n → Bool) (payload : FreeName es bits → Bool)
    (valid : Independent es.toList bits) :
    (embed es).PinsHold (extend es bits payload) ∧ Legal false ((embed es).glyphs (extend es bits payload)) := by
  apply (seams_exact es _).mpr
  refine ⟨(pins_exact es _).mpr ⟨fun i => ?_,fun j => ?_⟩,fun j => ?_⟩
  · rw [extend_vertex]
    cases bits i <;> simp [glyphOf]
  · rw [extend_auxiliary]
    split
    · split <;> simp
    · split <;> simp
  · have checked := valid _ (Array.getElem_mem_toList j.isLt)
    simp only [extend_auxiliary,extend_vertex]
    split
    · rename_i free
      have ⟨west,north⟩ := free
      generalize payload ⟨j,free⟩ = side
      rw [west,north]
      cases side <;> decide
    · cases a : bits (es[j.val]).1 <;> cases b : bits (es[j.val]).2 <;>
        simp [glyphOf,a,b,horizontal,vertical,up,low,both,Glyph.blank] at checked ⊢

theorem extend_decodeFree (es : Edges n) (bits : Fin n → Bool) (pick : Values es)
    (pinned : (embed es).PinsHold pick) (legal : Legal false ((embed es).glyphs pick))
    (read : ∀ i, pick (vertex es.size i) = glyphOf (bits i)) :
    extend es bits (decodeFree es bits pick) = pick := by
  funext name
  refine Fin.addCases (fun i => ?_) (fun j => ?_) name
  · exact (extend_vertex es bits _ i).trans (read i).symm
  · change extend es bits (decodeFree es bits pick) (auxiliary n j) = pick (auxiliary n j)
    rw [extend_auxiliary]
    have aux := ((pins_exact es pick).mp pinned).2 j
    have ⟨h,v⟩ := ((seams_exact es pick).mp ⟨pinned,legal⟩).2 j
    rw [read] at h v
    split
    · unfold decodeFree
      rcases aux with side|side <;> rw [side] <;> rfl
    · rename_i notFree
      cases a : bits (es[j.val]).1 <;> cases b : bits (es[j.val]).2
      · exact False.elim (notFree ⟨a,b⟩)
      · rcases aux with lo|hi <;> simp_all [glyphOf,vertical,low,up,both]
      · rcases aux with lo|hi <;> simp_all [glyphOf,horizontal,low,up,both]
      · rcases aux with lo|hi <;> simp_all [glyphOf,horizontal,vertical,low,up,both]

theorem projected_exact (es : Edges n) (bits : Fin n → Bool) :
    (∃ pick, (embed es).PinsHold pick ∧ Legal false ((embed es).glyphs pick) ∧
      ∀ i, pick (vertex es.size i) = glyphOf (bits i)) ↔ Independent es.toList bits := by
  constructor
  · rintro ⟨pick,pinned,legal,read⟩
    intro e listed
    obtain ⟨j,h,found⟩ := Array.mem_iff_getElem.mp (Array.mem_toList.mp listed)
    subst e
    let idx : Fin es.size := ⟨j,h⟩
    have seams := ((seams_exact es pick).mp ⟨pinned,legal⟩).2 idx
    rw [read,read] at seams
    have shape := ((pins_exact es pick).mp pinned).2 idx
    change (bits (es[idx.val]).1 && bits (es[idx.val]).2) = false
    cases a : bits (es[idx.val]).1 <;> cases b : bits (es[idx.val]).2 <;> try rfl
    rcases shape with side|side <;>
      simp [side,a,b,glyphOf,horizontal,vertical,both,low,up,Glyph.blank] at seams
  · intro valid
    have accepted := extend_valid es bits (fun _ => true) valid
    exact ⟨_,accepted.1,accepted.2,extend_vertex es bits _⟩


abbrev LifeProgram (es : Edges n) := Program (embed es) false

def program (es : Edges n) (bits : Fin n → Bool) (payload : FreeName es bits → Bool)
    (valid : Independent es.toList bits) : LifeProgram es :=
  let values := Vector.ofFn (extend es bits payload)
  have read : values.get = extend es bits payload := funext (fun i => Vector.getElem_ofFn i.isLt)
  let verified := extend_valid es bits payload valid
  ⟨values,read ▸ verified.1,read ▸ verified.2⟩

theorem program_values (es : Edges n) (bits : Fin n → Bool) (payload : FreeName es bits → Bool)
    (valid : Independent es.toList bits) :
    (program es bits payload valid).values.get = extend es bits payload :=
  funext (fun i => Vector.getElem_ofFn i.isLt)

def admit (es : Edges n) (bits : Fin n → Bool) : Option (LifeProgram es) :=
  if pass : IndependentEncoding.Independent.check es.toList bits = true then
    some (program es bits (fun _ => true) ((IndependentEncoding.Independent.check_exact es.toList bits).mp pass))
  else none

theorem admit_exists (es : Edges n) (bits : Fin n → Bool) :
    (∃ p, admit es bits = some p) ↔ Independent es.toList bits := by
  unfold admit
  split
  · rename_i pass
    exact ⟨fun _ => (IndependentEncoding.Independent.check_exact es.toList bits).mp pass,fun _ => ⟨_,rfl⟩⟩
  · rename_i fail
    exact ⟨by simp,fun valid => False.elim (fail ((IndependentEncoding.Independent.check_exact es.toList bits).mpr valid))⟩

open IndexedStrips.Tight2 (Block)

def address (es : Edges n) (name : Fin n) : Block := (((3*(2*es.size+name.val) : Nat) : Int),0)

theorem address_read (es : Edges n) (name : Fin n) :
    (embed es).placements.get none (address es name) = some (vertex es.size name) := by
  have fits : 2*es.size+name.val < (pieces es).size := by
    have bound := name.isLt
    simp [pieces]
    omega
  let i : Fin (pieces es).size := ⟨_,fits⟩
  have atIndex : (pieces es)[i.val] = .solo (vertex es.size name) := by
    unfold pieces
    dsimp only [i]
    rw [Array.getElem_append_right (by simp; omega),Array.getElem_ofFn]
    congr 2
    apply Fin.ext
    simp
    omega
  exact Motifs.solo_read i _ atIndex

theorem read_vertex (es : Edges n) (p : LifeProgram es) (name : Fin n) :
    evolve (rule false) 2 p.decode (outputSite false (address es name)) =
    ((p.values.get (vertex es.size name)).below && (p.values.get (vertex es.size name)).above) := by
  rw [p.seam_two]
  change ((Placement.render p.values.get ((embed es).placements.get none (address es name))).below &&
    (Placement.render p.values.get ((embed es).placements.get none (address es name))).above) = _
  rw [address_read]
  rfl

private theorem appears (es : Edges n) (name : Fin (n+es.size)) :
    ∃ pos, (embed es).placements.get none pos = some name := by
  refine Fin.addCases (fun i => ⟨address es i,address_read es i⟩) (fun j => ?_) name
  let x := auxiliary n j
  let y := vertex es.size (es[j.val]).1
  have listed := (east_piece es x y).mpr ⟨j,rfl,rfl⟩
  have paired := (Motifs.east_exact (pieces es) x y).mpr listed
  obtain ⟨pos,found,_⟩ := (Placement.mem_edges _ _ _).mp paired
  exact ⟨pos,found⟩

def readInitial (high : Bool) (plane : Config) (b : Block) : Glyph :=
  let d := IndexedStrips.Tight2.translation (dx high) (dy high) b
  ⟨plane (add (0,-2) d),plane (add (0,2) d)⟩

theorem readInitial_forecast (high : Bool) (glyphs : Block → Glyph) (b : Block) :
    readInitial high (forecast high glyphs 0) b = glyphs b := by
  unfold readInitial forecast
  dsimp only
  rw [IndexedStrips.Tight2.view_local _ _ (bandWidth high) (bandHeight high)
    (by cases high <;> decide) (by cases high <;> decide) (by cases high <;> decide) (by cases high <;> decide)
    _ _ _ _ (0,-2) (by cases high <;> decide) (by cases high <;> decide),
    IndexedStrips.Tight2.view_local _ _ (bandWidth high) (bandHeight high)
    (by cases high <;> decide) (by cases high <;> decide) (by cases high <;> decide) (by cases high <;> decide)
    _ _ _ _ (0,2) (by cases high <;> decide) (by cases high <;> decide)]
  change Glyph.mk ((glyphs b).seed (0,-2)) ((glyphs b).seed (0,2)) = glyphs b
  rcases glyphs b with ⟨a,c⟩
  cases a <;> cases c <;> decide

theorem readInitial_exact {pr : Problem m} {high : Bool} (p : Program pr high) (b : Block) :
    readInitial high p.decode b = p.glyphs b :=
  readInitial_forecast high p.glyphs b

/-- Every vertex and auxiliary is present in a slot, so the full initial
    plane distinguishes even the free completion bits. -/
theorem decode_injective (es : Edges n) (p q : LifeProgram es) (same : p.decode = q.decode) : p = q := by
  have values : p.values = q.values := by
    apply Vector.ext
    intro i inside
    obtain ⟨pos,found⟩ := appears es ⟨i,inside⟩
    have glyphs : p.glyphs pos = q.glyphs pos := by
      rw [← readInitial_exact,← readInitial_exact,same]
    change Placement.render p.values.get ((embed es).placements.get none pos) =
      Placement.render q.values.get ((embed es).placements.get none pos) at glyphs
    rw [found] at glyphs
    exact glyphs
  rcases p with ⟨a,_,_⟩
  rcases q with ⟨b,_,_⟩
  cases values
  rfl


/-- The visible independent-set constraint holds for the actual seam
    reads, even though the physical completions can have different seeds. -/
theorem physical_projection_exact (es : Edges n) (bits : Fin n → Bool) :
    (∃ p : LifeProgram es, ∀ i, evolve (rule false) 2 p.decode (outputSite false (address es i)) = bits i) ↔
      Independent es.toList bits := by
  constructor
  · rintro ⟨p,read⟩
    apply (projected_exact es bits).mp
    refine ⟨p.values.get,p.pins,p.legal,fun i => ?_⟩
    have output := read i
    rw [read_vertex] at output
    have shape := ((pins_exact es p.values.get).mp p.pins).1 i
    rcases shape with g|g <;> rw [g] at output ⊢
    · change false = bits i at output
      rw [← output]
      rfl
    · change true = bits i at output
      rw [← output]
      rfl
  · intro valid
    let p := program es bits (fun _ => true) valid
    refine ⟨p,fun i => ?_⟩
    rw [read_vertex,show p.values.get = extend es bits _ from program_values es bits _ valid,extend_vertex]
    cases bits i <;> rfl

end CVLab.DelayedBlocks.Dense.Named.LifeIndependent
