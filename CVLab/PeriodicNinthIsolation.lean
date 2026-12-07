import CVLab.PeriodicNinthTerminal
import CVLab.PeriodicGapLaneProof
import CVLab.PeriodicPackedLayerWindow

namespace CVLab.PeriodicColumns

/-- The left edge at age seventeen reads fourteen exterior erosion
bits, three fixed zeros at the guard, and then a solid live suffix. -/
private def edgeMask (exterior : Bool) (i : Nat) : BitVec 2048 :=
  if i < 14 then
    if exterior then gapInputBlock 14 i 11 0 0 true else 0
  else if 17 ≤ i then BitVec.allOnes 2048 else 0

private def ninthEdgeInput (exterior : Bool) : Vector (Vector (BitVec 2048) 9) 49 :=
  Vector.ofFn fun i => erodedLayers 9 0 (edgeMask exterior i.val)

private def ninthEdgePlane (high exterior : Bool) : BitVec (2048*17) :=
  packedLayerPlane high 17 16 (ninthEdgeInput exterior) ⟨8,by decide⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem ninthEdge_checked (high : Bool) :
    ninthEdgePlane high true = ninthEdgePlane high false := by
  cases high <;> decide +kernel

private theorem ninthEdgeInput_read (exterior : Bool) (row : Int → Bool) (a : Int)
    (guard : row (a-1) = false) (solid : ∀ x, a ≤ x → x ≤ a+33 → row x = true)
    (lane : Nat) (fits : lane < 2048)
    (sample : ∀ k : Nat, k < 14 →
      (if exterior then (gapLaneWord 14 lane).getD k false else false) = rowErode row (a-16+k)) :
    (ninthEdgeInput exterior).map (fun column => column.map (·.getLsbD lane)) =
      Vector.ofFn (fun i : Fin 49 => erodedLayers 9 false (rowErode row (a-16+i.val))) := by
  apply Vector.ext
  intro k bound
  obtain ⟨left,center,right⟩ := eroded_ring row (a-1) guard
  have word : (edgeMask exterior k).getLsbD lane = rowErode row (a-16+k) := by
    unfold edgeMask
    by_cases outside : k < 14
    · rw [if_pos outside]
      cases exterior with
      | false =>
        have zero : (0 : BitVec 2048).getLsbD lane = false := BitVec.getLsbD_zero
        simpa only [Bool.false_eq_true,if_false,zero] using sample k outside
      | true =>
        simp only [if_true]
        have bit := gapInputBlock_read 14 k 11 0 0 true lane fits
        rw [bit]
        change (gapLaneWord 14 (0+lane%2048)).getD k false = rowErode row (a-16+k)
        rw [Nat.zero_add,Nat.mod_eq_of_lt fits]
        exact sample k outside
    · rw [if_neg outside]
      by_cases within : 17 ≤ k
      · rw [if_pos within,BitVec.getLsbD_allOnes,decide_eq_true fits,rowErode,
          solid _ (by omega) (by omega),solid _ (by omega) (by omega),solid _ (by omega) (by omega)]
        rfl
      · have whereAt : a-16+(k : Int) = a-1-1 ∨ a-16+(k : Int) = a-1 ∨
            a-16+(k : Int) = a-1+1 := by omega
        have zero : (0 : BitVec 2048).getLsbD lane = false := BitVec.getLsbD_zero
        rw [if_neg within,zero]
        rcases whereAt with eq | eq | eq <;> rw [eq]
        · exact left.symm
        · exact center.symm
        · exact right.symm
  have blank : (0 : BitVec 2048).getLsbD lane = false := BitVec.getLsbD_zero
  apply Vector.ext
  intro d dh
  simp only [ninthEdgeInput,Vector.getElem_map,Vector.getElem_ofFn,erodedLayers,Fin.val_mk,blank]
  split
  · exact word
  · exact blank

private theorem ninthEdgeReplay_read (high exterior : Bool) (row : Int → Bool) (origin a : Int)
    (guard : row (a-1) = false) (solid : ∀ x, a ≤ x → x ≤ a+33 → row x = true)
    (j : Fin 17) (lane : Nat) (fits : lane < 2048)
    (sample : ∀ i : Nat, i < 14 →
      (if exterior then (gapLaneWord 14 lane).getD i false else false) = rowErode row (a-16+i)) :
    (ninthEdgePlane high exterior).getLsbD (2048*j.val+lane) =
      (movingLayerColumn high row origin 9 17 (a+j.val))[8] := by
  rw [ninthEdgePlane,packedLayerPlane_read high 17 16 _ _ j lane fits]
  have states := runColumnWindow_map (packedLayerStep high) (layerColumnStep high)
    (fun v => v.map (·.getLsbD lane)) (packedLayerStep_read high lane fits) 17 16 (ninthEdgeInput exterior)
  rw [ninthEdgeInput_read exterior row a guard solid lane fits sample] at states
  have physical := states.trans (erodedLayerWindow_exact high row origin 9 16 17 a)
  simpa only [Vector.getElem_map,Vector.getElem_ofFn] using
    congrArg (fun v : Vector (Vector Bool 9) 17 => (v[j.val])[8]) physical

private theorem ninthEdge_left (high : Bool) (row : Int → Bool) (origin a b : Int)
    (wide : a+33 ≤ b) (solid : ∀ z, a ≤ z → z ≤ b → row z = true)
    (guard : row (a-1) = false) (j : Fin 17) :
    (movingLayerColumn high row origin 9 17 (a+j.val))[8] =
      (movingLayerColumn high (liveInterval a b) origin 9 17 (a+j.val))[8] := by
  obtain ⟨lane,legal,words⟩ := gapLane_sample row (a-16) 14
  have fits : lane < 2048 := Nat.lt_of_lt_of_le legal (by decide +kernel)
  have actual := ninthEdgeReplay_read high true row origin a guard (fun z l r => solid z l (by omega))
    j lane fits (fun i fit => by simpa only [if_true] using words i fit)
  let isolated := liveInterval a b
  have isLive (z : Int) (lo : a ≤ z) (hi : z ≤ a+33) : isolated z = true :=
    decide_eq_true ⟨lo,by omega⟩
  have entry (i : Nat) (fit : i < 14) :
      (if false then (gapLaneWord 14 lane).getD i false else false) =
        rowErode isolated (a-16+i) := by
    have before : isolated (a-16+i) = false := decide_eq_false (by omega)
    simp only [rowErode,before,Bool.and_false,Bool.false_and,Bool.false_eq_true,if_false]
  have ref := ninthEdgeReplay_read high false isolated origin a (decide_eq_false (by omega)) isLive
    j lane fits entry
  rw [ninthEdge_checked] at actual
  exact actual.symm.trans ref

private theorem ninthFrame_at_start (high : Bool) (row : Int → Bool) (origin a b : Int)
    (wide : a+33 ≤ b) (solid : ∀ x, a ≤ x → x ≤ b → row x = true)
    (left : row (a-1) = false) (right : row (b+1) = false) (x : Int) (lo : a ≤ x) (hi : x ≤ b) :
    (movingLayerColumn high row origin 9 17 x)[8] =
      (movingLayerColumn high (liveInterval a b) origin 9 17 x)[8] := by
  by_cases nearLeft : x < a+17
  · let j : Fin 17 := ⟨(x-a).toNat,by omega⟩
    have whereAt : a+(j.val : Int) = x := by dsimp [j]; omega
    simpa only [whereAt] using ninthEdge_left high row origin a b wide solid left j
  · by_cases nearRight : b-17 < x
    · let j : Fin 17 := ⟨(b-x).toNat,by omega⟩
      have whereAt : -b+(j.val : Int) = -x := by dsimp [j]; omega
      let reflected := fun z => row (-z)
      have matchRow : (fun z => liveInterval a b (-z)) = liveInterval (-b) (-a) := by
        funext z
        apply Bool.eq_iff_iff.mpr
        simp only [liveInterval,decide_eq_true_eq]
        omega
      have range (z : Int) (l : -b ≤ z) (r : z ≤ -a) : reflected z = true :=
        solid (-z) (by omega) (by omega)
      have guard : reflected (-b-1) = false := by
        simpa only [reflected,show -(-b-1) = b+1 by omega] using right
      have mirror := ninthEdge_left high reflected origin (-b) (-a) (by omega) range guard j
      rw [whereAt] at mirror
      let depth : Fin 9 := ⟨8,by decide⟩
      rw [movingLayerColumn_read high _ origin 9 17 (-x) depth,
        movingLayerColumn_read high _ origin 9 17 (-x) depth] at mirror
      rw [movingLayerColumn_read high _ origin 9 17 x depth,movingLayerColumn_read high _ origin 9 17 x depth]
      have calcRead (source : Int → Bool) :
          evolve (planarRule high) 17 (rowSeed origin source) (x,origin-(17 : Nat)+(depth.val : Int)) =
          evolve (planarRule high) 17 (rowSeed origin (fun z => source (-z))) (-x,origin-(17 : Nat)+(depth.val : Int)) :=
        row_flip _ source origin 17 (x,origin-(17 : Nat)+(depth.val : Int))
      rw [calcRead row,calcRead (liveInterval a b),matchRow]
      exact mirror
    · let isolated := liveInterval a b
      have same (z : Int) (l : x-16 ≤ z) (r : z ≤ x+16) :
          rowErode row z = rowErode isolated z := by
        have bit (y : Int) (lower : x-17 ≤ y) (upper : y ≤ x+17) : row y = isolated y :=
          (solid y (by omega) (by omega)).trans (decide_eq_true ⟨by omega,by omega⟩).symm
        simp only [rowErode,bit (z-1) (by omega) (by omega),bit z (by omega) (by omega),
          bit (z+1) (by omega) (by omega)]
      have input :
          (Vector.ofFn fun j : Fin 33 => erodedLayers 9 false (rowErode row (x-16+j.val))) =
          (Vector.ofFn fun j : Fin 33 => erodedLayers 9 false (rowErode isolated (x-16+j.val))) := by
        apply Vector.ext
        intro i fits
        simp only [Vector.getElem_ofFn]
        rw [same _ (by omega) (by omega)]
      let i : Fin 9 := ⟨8,by decide⟩
      rw [movingLayerColumn_read high _ origin 9 17 x i,movingLayerColumn_read high _ origin 9 17 x i,
        ← erodedLayerCone_read high row origin 9 16 x i,← erodedLayerCone_read high isolated origin 9 16 x i]
      exact congrArg (fun v : Vector (Vector Bool 9) 33 => (runColumnCone (layerColumnStep high) 16 v)[i.val]) input

/-- Once the width is at least 34, the nine-line interval at age 17
agrees with its isolated donor. Permanent blank guard columns then
keep the two evolutions equal at every subsequent age. -/
theorem ninth_run_isolate (high : Bool) (settled : NinthGuardsSettle high) (row : Int → Bool)
    (origin a b : Int) (wide : a+33 ≤ b) (solid : ∀ x, a ≤ x → x ≤ b → row x = true)
    (left : row (a-1) = false) (right : row (b+1) = false) (t : Nat) (late : 17 ≤ t)
    (x : Int) (lo : a ≤ x) (hi : x ≤ b) :
    evolve (planarRule high) t (rowSeed origin row) (x,origin-t+8) =
      evolve (planarRule high) t (rowSeed origin (liveInterval a b)) (x,origin-t+8) := by
  let isolated := liveInterval a b
  let rule := planarRule high
  have ready : ninthCutClock high 8 ≤ 17 := by cases high <;> decide
  have prior : eighthHoleSettled high ≤ 17 := by cases high <;> decide
  have isoLeft : isolated (a-1) = false := decide_eq_false (by omega)
  have isoRight : isolated (b+1) = false := decide_eq_false (by omega)
  have guardEqual (age : Nat) (past : 17 ≤ age) (z : Int)
      (dead : row z = false) (deadIso : isolated z = false) :
      (ninthReplay rule row age).column z = (ninthReplay rule isolated age).column z := by
    have earlier (source : Int → Bool) (hole : source z = false) :=
      eighth_column_hole high source z hole age (Nat.le_trans prior past)
    have latest (source : Int → Bool) (hole : source z = false) :
        (ninthReplay rule source age).2 z = false := by
      rw [ninth_exact rule (ruleChoice high) source origin]
      exact settled source origin z hole age (Nat.le_trans ready past) 8 (by decide)
    rw [NinthRows.column,NinthRows.column,ninth_prefix,ninth_prefix,earlier row dead,
      earlier isolated deadIso,latest row dead,latest isolated deadIso]
  have persist (n : Nat) (y : Int) (lower : a ≤ y) (upper : y ≤ b) :
      (ninthReplay rule row (17+n)).2 y =
        (ninthReplay rule isolated (17+n)).2 y := by
    induction n generalizing y with
    | zero =>
      have base := ninthFrame_at_start high row origin a b wide solid left right y lower upper
      let depth : Fin 9 := ⟨8,by decide⟩
      rw [movingLayerColumn_read high _ origin 9 17 y depth,
        movingLayerColumn_read high _ origin 9 17 y depth] at base
      rw [ninth_exact rule (ruleChoice high) row origin,ninth_exact rule (ruleChoice high) isolated origin]
      exact base
    | succ n ih =>
      have related (z : Int) (l : a-1 ≤ z) (r : z ≤ b+1) :
          (ninthReplay rule row (17+n)).column z = (ninthReplay rule isolated (17+n)).column z := by
        by_cases within : a ≤ z ∧ z ≤ b
        · have earlier := eighth_run_isolate high row a b (by omega) solid left right (17+n) (by omega)
            z within.1 within.2
          rw [NinthRows.column,NinthRows.column,ninth_prefix,ninth_prefix,earlier,ih z within.1 within.2]
        · rcases (show z = a-1 ∨ z = b+1 by omega) with rfl | rfl
          · exact guardEqual _ (by omega) _ left isoLeft
          · exact guardEqual _ (by omega) _ right isoRight
      have equal :
          (ninthReplay rule row ((17+n)+1)).column y =
            (ninthReplay rule isolated ((17+n)+1)).column y := by
        change (ninthTick rule (ninthReplay rule row (17+n))).column y =
          (ninthTick rule (ninthReplay rule isolated (17+n))).column y
        rw [ninthTick_column,ninthTick_column,related (y-1) (by omega) (by omega),
          related y (by omega) (by omega),related (y+1) (by omega) (by omega)]
      exact congrArg NinthColumn.ninth equal
  have result := persist (t-17) x lo hi
  rw [show 17+(t-17) = t by omega,ninth_exact rule (ruleChoice high) row origin,
    ninth_exact rule (ruleChoice high) isolated origin] at result
  exact result

end CVLab.PeriodicColumns
