import CVLab.Certificates.TwoStepSpatialHighLifeGraph
import CVLab.CutObservationRank

namespace CVLab

set_option maxRecDepth 24000
set_option maxHeartbeats 45000000
set_option Elab.async false

def highLifeCutRankPrefixes : Array (List (Fin 128)) :=
  #[[0, 16, 65, 0, 6, 1], [0, 16, 65, 16, 7], [0, 16, 65, 16, 6], [0, 16, 65, 0, 81], [0, 16, 65, 0, 80], [0, 16, 65, 0, 73], [0, 16, 65, 0, 72], [0, 16, 65, 0, 6],
    [6, 29, 81, 93], [6, 29, 81, 92], [6, 0, 80, 7], [6, 0, 80, 6], [1, 0, 72, 23], [1, 0, 72, 22], [0, 103, 0, 80], [0, 80, 23, 25],
    [0, 80, 23, 24], [0, 80, 22, 89], [0, 80, 22, 88], [0, 80, 7, 0], [0, 70, 89, 0], [0, 70, 0, 80], [0, 24, 12, 1], [0, 24, 12, 0],
    [0, 24, 0, 81], [0, 24, 0, 80], [0, 24, 0, 17], [0, 24, 0, 16], [0, 17, 94, 0], [0, 16, 65, 95], [0, 16, 65, 17], [0, 16, 65, 16],
    [0, 16, 65, 0], [0, 16, 64, 1], [0, 16, 64, 0], [0, 12, 0, 89], [0, 12, 0, 88], [13, 80, 87], [13, 80, 86], [8, 16, 7],
    [8, 16, 6], [6, 36, 80], [6, 36, 36], [6, 0, 80], [1, 66, 80], [1, 66, 36], [1, 16, 73], [1, 16, 6],
    [1, 16, 0], [1, 0, 72], [1, 0, 9], [0, 86, 92], [0, 80, 80], [0, 80, 13], [0, 80, 12], [0, 24, 13],
    [0, 20, 95], [0, 17, 95], [52, 0], [8, 16], [7, 29], [1, 82], [1, 66], [1, 0]]

private def suffixes : Array (List (Fin 128)) :=
  #[[], [0], [2], [3], [5], [6], [8], [9],
    [12], [13], [16], [17], [21], [22], [25], [26],
    [29], [36], [48], [64], [66], [67], [71], [72],
    [80], [86], [88], [92], [93], [94], [98], [103],
    [1, 0], [2, 0], [7, 0], [8, 0], [12, 0], [17, 0], [22, 0], [24, 0],
    [25, 0], [36, 0], [66, 0], [70, 0], [71, 0], [72, 0], [73, 0], [81, 0],
    [88, 0], [89, 0], [92, 0], [93, 0], [95, 0], [124, 0], [0, 2], [6, 2],
    [8, 2], [24, 2], [70, 2], [80, 2], [88, 2], [7, 3], [66, 5], [80, 6]]

private def rows : Array Nat :=
  #[0xccffbf5ddbbffade, 0xdfffffffffffffff, 0xe85b3c1592bc6ad0, 0xe85f7c9597feeefa, 0xc048200180000000, 0xec5bbf159abd48d4,
    0xe8482c0182384010, 0x8c1312159ab84050, 0x8c0312159a900050, 0xccb33e15dbb84058, 0xc2339c2623f9419f, 0x20680a2254181af,
    0x8401000510900000, 0xc0220c00033c48d8, 0x5d934c12b2ba96, 0xc2482003a1400009, 0x20000000408c0, 0xc0a22c01433c48d8,
    0x221400009, 0x407c9800fe7ccfe, 0x8401520f56d00031, 0x130280a22141158f, 0xfb57fcb627fff5bf, 0xcc4b32159a900050,
    0xecff3c95d7fceafa, 0x8411761f56f42231, 0x1313b4b623f5358f, 0x302a4322145218f, 0x5d930c12b23a10, 0x13a6e4b22547b5af,
    0x9703d2af77d115bf, 0x11100402b00000, 0xcc5fb35d9abefad6, 0xe85f3c9597fceafa, 0xec5b3e159abc48d0, 0xec5b3e159ab84050,
    0xcc331e159bb84058, 0xc2379ca627f9c1bf, 0xcc231e159bbc48d8, 0x845dd3cd17f2bebe, 0x845d93cd17f2babe, 0xc0ea2c01c33c48d8,
    0x8603d22f57d101b7, 0xfb5ffffe37ffffbf, 0xfb5fffbe37ffffbf, 0xcc6b3e159bb84058, 0xc4692c0593b84018, 0xc4a52c8557f8c03a,
    0x1713bdb62bf57ddf, 0x61399260bf549d6, 0x34ea73e31d73b9f, 0x25f932e33f33b9f, 0x1306e4b22547b5af, 0x4c830c10923a10,
    0x8e5f93ffbffbfbff, 0x84139b051ab940d4, 0xec511e0512b84010, 0x5dd24412b286b6, 0xf95dfed632fef7bf, 0xc4210c0513b84018,
    0x1503ad922ae575dd, 0x8c139b159abd48d4, 0x8603802711d10186, 0xec5f3c9597fceafa]

private def basis : List PivotRow :=
  [⟨63,0xccffbf5ddbbffade,0x1⟩, ⟨62,0x40ecad484107ba8e,0x81⟩, ⟨61,0x24a483484903900e,0x5⟩,
    ⟨60,0x130040a224400521,0x3⟩, ⟨59,0xcb79f5c5bbffade,0x11⟩, ⟨58,0x400830008012204,0x24⟩,
    ⟨57,0x27bbc27a3f9419f,0x410⟩, ⟨56,0x179181582bc6010,0x8000410⟩, ⟨55,0xa50e4cd996988a,0x10b5⟩,
    ⟨54,0x4c81480007ba86,0x201⟩, ⟨53,0x31bdcd86bf7ab6,0xe11⟩, ⟨52,0x13101410842ac0,0x44⟩,
    ⟨51,0xc800191039a4e,0x400007⟩, ⟨50,0x440800542842a,0xc⟩, ⟨49,0x3101410ac6ac0,0x1c4⟩,
    ⟨48,0x11204129d4010,0x4381⟩, ⟨47,0xc23003722f5c,0xca59⟩, ⟨46,0x401010422602,0x2c48⟩,
    ⟨45,0x360a560e4433,0x2003dc8⟩, ⟨44,0x11301931094a,0x2f571⟩, ⟨43,0xb240b39095a,0xaf49d⟩,
    ⟨42,0x7fc877273fa,0x108b4e9⟩, ⟨41,0x21002352210,0x14245⟩, ⟨40,0x13a4d060d69,0x138b7c⟩,
    ⟨39,0xaa037d5719,0x2303c89a⟩, ⟨38,0x4000008086,0x10004000⟩, ⟨37,0x2004421522,0x20881f⟩,
    ⟨36,0x1012386000,0x63101c4⟩, ⟨35,0x8de3adc24,0x13503003d⟩, ⟨34,0x59359200a,0x2000052b5f79⟩,
    ⟨33,0x221400009,0x40000⟩, ⟨32,0x100000000,0x1000022200⟩, ⟨31,0x82384010,0x830390⟩,
    ⟨30,0x46320632,0x8023334304⟩, ⟨29,0x21000008,0x40340000⟩, ⟨28,0x133028c8,0x81106316396⟩,
    ⟨27,0xd6a84ec,0x1280072134d5c⟩, ⟨26,0x5b674be,0x428011bbb3170⟩, ⟨25,0x2784202,0x206312d84⟩,
    ⟨24,0x140000a,0x2200000404⟩, ⟨23,0xb168d0,0xc28230b9a3d7b⟩, ⟨22,0x40ba16,0x575a22ca5⟩,
    ⟨21,0x2c4880,0x5000000180⟩, ⟨20,0x140880,0x605000831310⟩, ⟨19,0x84200,0x86300180⟩,
    ⟨18,0x40880,0xc00000000⟩, ⟨17,0x20000,0x18200000008⟩, ⟨16,0x1b804,0x20673920130⟩,
    ⟨15,0xba1c,0x40775b624a1⟩, ⟨14,0x7888,0x1126c38597277f⟩, ⟨13,0x3a9a,0x1c0765b664a1⟩,
    ⟨12,0x1a9a,0x2c1c277db668a1⟩, ⟨11,0x881,0x3040cc4200000⟩, ⟨10,0x53a,0x410098ae1266521⟩,
    ⟨9,0x210,0xe07e06b22814⟩, ⟨8,0x180,0x1000040c8418000c⟩, ⟨7,0x8e,0x10836e673472a6d⟩,
    ⟨6,0x4e,0x98de9a7284034b⟩, ⟨5,0x34,0x2a439638b112bec⟩, ⟨4,0x19,0x2113003b45766ca0⟩,
    ⟨3,0x8,0x800843200140e04⟩, ⟨2,0x7,0x81a716a62ad02b0d⟩, ⟨1,0x2,0x7cf9f7ff30463f⟩,
    ⟨0,0x1,0x4000040040201000⟩]

private def language (word : List (Fin 128)) : Bool :=
  highLifeTwoStepRecognizer.emit (highLifeTwoStepRecognizer.run highLifeTwoStepStart word)

private def rowCheck (i : Fin 64) : Bool :=
  decide (cutObservationRow language (fun p : Fin 64 => highLifeCutRankPrefixes[p.val]!) suffixes[i.val]! = rows[i.val]!)

private theorem rowsChecked0 : ∀ i : Fin 4,
    rowCheck ⟨0 + i.val, by have := i.isLt; omega⟩ = true := by
  decide +kernel

private theorem rowsChecked1 : ∀ i : Fin 4,
    rowCheck ⟨4 + i.val, by have := i.isLt; omega⟩ = true := by
  decide +kernel

private theorem rowsChecked2 : ∀ i : Fin 4,
    rowCheck ⟨8 + i.val, by have := i.isLt; omega⟩ = true := by
  decide +kernel

private theorem rowsChecked3 : ∀ i : Fin 4,
    rowCheck ⟨12 + i.val, by have := i.isLt; omega⟩ = true := by
  decide +kernel

private theorem rowsChecked4 : ∀ i : Fin 4,
    rowCheck ⟨16 + i.val, by have := i.isLt; omega⟩ = true := by
  decide +kernel

private theorem rowsChecked5 : ∀ i : Fin 4,
    rowCheck ⟨20 + i.val, by have := i.isLt; omega⟩ = true := by
  decide +kernel

private theorem rowsChecked6 : ∀ i : Fin 4,
    rowCheck ⟨24 + i.val, by have := i.isLt; omega⟩ = true := by
  decide +kernel

private theorem rowsChecked7 : ∀ i : Fin 4,
    rowCheck ⟨28 + i.val, by have := i.isLt; omega⟩ = true := by
  decide +kernel

private theorem rowsChecked8 : ∀ i : Fin 4,
    rowCheck ⟨32 + i.val, by have := i.isLt; omega⟩ = true := by
  decide +kernel

private theorem rowsChecked9 : ∀ i : Fin 4,
    rowCheck ⟨36 + i.val, by have := i.isLt; omega⟩ = true := by
  decide +kernel

private theorem rowsChecked10 : ∀ i : Fin 4,
    rowCheck ⟨40 + i.val, by have := i.isLt; omega⟩ = true := by
  decide +kernel

private theorem rowsChecked11 : ∀ i : Fin 4,
    rowCheck ⟨44 + i.val, by have := i.isLt; omega⟩ = true := by
  decide +kernel

private theorem rowsChecked12 : ∀ i : Fin 4,
    rowCheck ⟨48 + i.val, by have := i.isLt; omega⟩ = true := by
  decide +kernel

private theorem rowsChecked13 : ∀ i : Fin 4,
    rowCheck ⟨52 + i.val, by have := i.isLt; omega⟩ = true := by
  decide +kernel

private theorem rowsChecked14 : ∀ i : Fin 4,
    rowCheck ⟨56 + i.val, by have := i.isLt; omega⟩ = true := by
  decide +kernel

private theorem rowsChecked15 : ∀ i : Fin 4,
    rowCheck ⟨60 + i.val, by have := i.isLt; omega⟩ = true := by
  decide +kernel

private theorem rowsChecked (state : Fin 64) : rowCheck state = true := by
  refine endpoint_verify_blocks (blockSize := 4) (by decide) rowCheck ?_ state
  intro ⟨b, bounded⟩
  have alternatives : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨
    b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 ∨
    b = 12 ∨ b = 13 ∨ b = 14 ∨ b = 15 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro offset inside
    exact rowsChecked0 ⟨offset.val, by omega⟩
  · intro offset inside
    exact rowsChecked1 ⟨offset.val, by omega⟩
  · intro offset inside
    exact rowsChecked2 ⟨offset.val, by omega⟩
  · intro offset inside
    exact rowsChecked3 ⟨offset.val, by omega⟩
  · intro offset inside
    exact rowsChecked4 ⟨offset.val, by omega⟩
  · intro offset inside
    exact rowsChecked5 ⟨offset.val, by omega⟩
  · intro offset inside
    exact rowsChecked6 ⟨offset.val, by omega⟩
  · intro offset inside
    exact rowsChecked7 ⟨offset.val, by omega⟩
  · intro offset inside
    exact rowsChecked8 ⟨offset.val, by omega⟩
  · intro offset inside
    exact rowsChecked9 ⟨offset.val, by omega⟩
  · intro offset inside
    exact rowsChecked10 ⟨offset.val, by omega⟩
  · intro offset inside
    exact rowsChecked11 ⟨offset.val, by omega⟩
  · intro offset inside
    exact rowsChecked12 ⟨offset.val, by omega⟩
  · intro offset inside
    exact rowsChecked13 ⟨offset.val, by omega⟩
  · intro offset inside
    exact rowsChecked14 ⟨offset.val, by omega⟩
  · intro offset inside
    exact rowsChecked15 ⟨offset.val, by omega⟩

private theorem rank_checked : verifyBasis 64
    ((List.ofFn (fun i : Fin 64 => suffixes[i.val]!)).map
      (cutObservationRow language (fun p : Fin 64 => highLifeCutRankPrefixes[p.val]!))) basis = true := by
  have exact (i : Fin 64) := of_decide_eq_true (rowsChecked i)
  change ∀ i : Fin 64, cutObservationRow language (fun p => highLifeCutRankPrefixes[p.val]!) suffixes[i.val]! =
    rows[i.val]! at exact
  rw [show ((List.ofFn (fun i : Fin 64 => suffixes[i.val]!)).map
      (cutObservationRow language (fun p : Fin 64 => highLifeCutRankPrefixes[p.val]!))) =
        List.ofFn (fun i : Fin 64 => rows[i.val]!) from by
      apply List.ext_getElem
      · simp
      · intro i first second
        simp only [List.getElem_map, List.getElem_ofFn]
        exact exact ⟨i, by simpa using second⟩]
  decide +kernel

/-- Any linear readout for the two-step planar language needs at least 64 features
on this finite sample, even for an arbitrary nonlinear feature encoder. -/
theorem highLife_two_step_cutRank_lower (observed : List (Fin 128) → Bool)
    (physical : ∀ word, observed word = true ↔ TwoStepPlanarRight highLife word)
    (features : List Nat)
    (reads : ∀ suffix : List (Fin 128), rowSpan 64 features
      (cutObservation observed (fun p : Fin 64 => highLifeCutRankPrefixes[p.val]!) suffix)) :
    64 ≤ features.length := by
  have same : observed = language := by
    funext w
    exact Bool.eq_iff_iff.mpr ((physical w).trans (highLife_two_step_recognizer_exact w).symm)
  have count : basis.length = 64 := rfl
  rw [same] at reads
  rw [← count]
  exact cutRank_le_linearReadout language _ _ basis features rank_checked (fun suffix _ => reads suffix)

end CVLab
