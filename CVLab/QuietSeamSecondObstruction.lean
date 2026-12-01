import CVLab.QuietSeamSecondBank

namespace CVLab.CausalColumnSeam.SecondCut

def boundaryIndex (b : Boundary) : Nat := b.1.val+4*b.2.1.val+16*b.2.2.1.val+64*b.2.2.2.val

private theorem boundaryIndex_bound (b : Boundary) : boundaryIndex b < 256 := by
  have a := b.1.isLt
  have c := b.2.1.isLt
  have d := b.2.2.1.isLt
  have e := b.2.2.2.isLt
  unfold boundaryIndex
  omega

def wordWindow (word row : Nat) (i : Fin 5) : Bool := word.testBit (row+i.val)

def wordLine (word : Nat) (y : Int) : Bool := if -2 ≤ y then word.testBit (y+2).toNat else false

private def RowClosed (high : Bool) (line : Fin 5 → Bool) (before after : Nat) : Prop :=
  ∀ a b c d e : Row,
    (before.testBit (boundaryIndex (a,b,c,d)) && !(after.testBit (boundaryIndex (b,c,d,e)))) = true →
    (clear high line (frame a (b,c,d,e)) && pulse high line (frame a (b,c,d,e))) = false

private inductive Trace (high : Bool) (word : Nat) : Nat → Nat → List Nat → Nat → Prop where
  | done (row mask : Nat) : Trace high word row mask [] mask
  | extend (closed : RowClosed high (wordWindow word row) before after)
      (remaining : Trace high word (row+1) after following last) : Trace high word row before (after::following) last

private theorem trace_end {high : Bool} {word row before last : Nat} {changes : List Nat}
    (trace : Trace high word row before changes last) (rows : Nat → Row)
    (present : before.testBit (boundaryIndex (boundary rows row)) = true)
    (live : ∀ i, row ≤ i → i < row+changes.length →
      (clear high (wordWindow word i) (streamFrame rows i) && pulse high (wordWindow word i) (streamFrame rows i)) = true) :
    last.testBit (boundaryIndex (boundary rows (row+changes.length))) = true := by
  induction trace with
  | done i mask => exact present
  | @extend i initial upcoming changes last closed remainder ih =>
    change last.testBit (boundaryIndex (boundary rows (i+(changes.length+1)))) = true
    have final : i+(changes.length+1) = i+1+changes.length := by omega
    rw [final]
    apply ih
    · rcases next : boundary rows (i+1) with ⟨b,c,d,e⟩
      cases possible : upcoming.testBit (boundaryIndex (b,c,d,e)) with
      | true => rfl
      | false =>
        have initialBit : initial.testBit (boundaryIndex (rows i,b,c,d)) = true := by
          rw [← history_reads rows i,next] at present
          exact present
        have guard : (initial.testBit (boundaryIndex (rows i,b,c,d)) &&
            !(upcoming.testBit (boundaryIndex (b,c,d,e)))) = true := by rw [initialBit,possible]; rfl
        have rejected := closed (rows i) b c d e guard
        rw [← next,frame_reads] at rejected
        have must := live i (by omega) (by simp)
        rw [rejected] at must
        contradiction
    · intro j lo hi
      exact live j (by omega) (by simp only [List.length_cons]; omega)

private theorem trace_forbidden (high : Bool) (word : Nat) (changes : List Nat)
    (trace : Trace high word 0 (2^256-1) changes 0) (tail : Nat) (fits : changes.length ≤ 2*tail+1)
    (line : Int → Bool) (rows : Int → Row)
    (same : ∀ i < changes.length+4, line ((i : Int)-2) = word.testBit i)
    (quiet : ∀ j, (tail : Int)-(tail : Int) ≤ j → j ≤ (tail : Int)+(tail : Int) →
      clear high (window line j) (window rows j) = true) :
    evolve (probeRule high) (2+tail) (seed line rows) (2+(tail : Int),(tail : Int)) = false := by
  apply Bool.eq_false_iff.mpr
  intro accepts
  have pulses := (quiet_second_exact high tail line rows tail quiet).mp accepts
  let stream := sampledRows 0 rows
  have started : (2^256-1).testBit (boundaryIndex (boundary stream 0)) = true := by
    simp only [Nat.testBit_two_pow_sub_one,decide_eq_true_eq,boundaryIndex_bound]
  have tracks (i : Nat) (_ : 0 ≤ i) (before : i < 0+changes.length) :
      (clear high (wordWindow word i) (streamFrame stream i) &&
        pulse high (wordWindow word i) (streamFrame stream i)) = true := by
    have ext : streamFrame stream i = window rows (i : Int) := by simpa only [Int.zero_add] using frame_sample 0 rows i
    have seam : wordWindow word i = window line (i : Int) := by
      funext j
      have size := j.isLt
      unfold wordWindow window
      rw [← same (i+j.val) (by omega),Int.natCast_add]
    rw [ext,seam]
    exact Bool.and_eq_true_iff.mpr ⟨quiet i (by omega) (by omega),pulses i (by omega) (by omega)⟩
  have impossible := trace_end trace stream started tracks
  simp at impossible

private def lifeMasks : List Nat := [
  3547497622263305798493357816127555755844531932740534937567505837759925392,
  3534152448652457856289723750405936992267473188165598669531635295884152832,
  1367540277187996051759915807027339903007423390472372292173141852361989292032,
  932895259075650343130756635526208755969888520711338815098031488437959278592,
  14657763256194225922371373863367587823893153708995309549130341506930840715264,
  14138227391400520148400379649744726363399044469495434249243087961023578120,0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem lifeTrace : Trace false 783 0 (2^256-1) lifeMasks 0 := by
  unfold lifeMasks
  repeat first | exact .done _ _ | refine .extend (by unfold RowClosed; decide +kernel) ?_

theorem life_clearance_obstruction (tail : Nat) (long : 3 ≤ tail) (line : Int → Bool) (rows : Int → Row)
    (agrees : ∀ i : Nat, i < 11 → line ((i : Int)-2) = (783 : Nat).testBit i)
    (quiet : ∀ j, 0 ≤ j → j ≤ 2*(tail : Int) → clear false (window line j) (window rows j) = true) :
    evolve life (2+tail) (seed line rows) (2+(tail : Int),(tail : Int)) = false := by
  exact trace_forbidden false 783 lifeMasks lifeTrace tail (by change 7 ≤ _; omega) line rows agrees
    (fun j lo hi => quiet j (by omega) (by omega))

private def highLifeMasks : List Nat := [
  0x337630787f78e2e0307601e8f6e8ac80d37632e8f6e8ac80b376b6e8bee8ec80,
  0x207e80367ee0e7fe20c600367086bff0d0c623367086bff0226e27388b38fc80,
  0x200820101e2061d820e801ae10a82e6610e8a0ae10a82e6620ea2228aea879d8,
  0x20200200a20135200a201980098102e02a2b0980098102e02a206280ab80bd2,
  0xe2039480b417600471039432915704047023943291570006e06302a305040,
  0x131e125c177c0000109e00c012c024c0039e12c012c024c013903060b06004c0,
  0x333030267e66e08030000028722828801200322872282880120032e83ee8e880,
  0x216000104910c26020100008c0080880c1100008c0080880a11282e80ee8c880,
  0x600106110e26000660080008088004266008000808800a26080808080e800,
  0x620207220e2a000660008600888001266200860088800026002288228e800,
  0x6620107910608000060008e008000010062008e00800000002008808886000,
  0x1019100260006000808080000012600080808000002262008008800000,
  0x620206220626000660080e080800002662080e08080000260022002206000,
  0x6620207a20600000060088608800001006208860880000000002a80aa86000,
  0x6000301b30026000000000800000001000000080000000200002a00aa00000,
  0x6600000000066000c600000080866000c60000008086600266000000008000,
  0x200010206008000000281028200010002028102820000000202820287008,
  0xa20031000a000980098002800a000980098002800a002280ab80b90,
  0x6203000030176004600300320017000460230032001700066023022300040,
  0x216024016600000001600401240208002160240124020800210206020600080,
  0x202000007440600020000008500808801000000850080880000002e806e86880,
  0x6880160080077e008000160006077000800116000607700008011001100000,
  0x1000000000000001000000000000002000000000000000000000000000,
  0x200000008000000000000000000000002000000000000000200040008000000,
  0x40004040004000004000000040400000400000000040000000004440,
  0x82000000000000002000000800000000200000080000000880000a0000000,
  0x1000002010200080100000201020208000000020102020801000000000000080,
  0x2000000000800000000008000800000000000800080000000202a802a88000,
  0x8001000000778000000100000177000000110000017700008011001101000,
  0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem highLifeTrace : Trace true 13121355872 0 (2^256-1) highLifeMasks 0 := by
  unfold highLifeMasks
  repeat first | exact .done _ _ | refine .extend (by unfold RowClosed; decide +kernel) ?_

theorem highLife_clearance_obstruction (tail : Nat) (long : 15 ≤ tail) (line : Int → Bool) (rows : Int → Row)
    (agrees : ∀ i : Nat, i < 34 → line ((i : Int)-2) = (13121355872 : Nat).testBit i)
    (quiet : ∀ j, 0 ≤ j → j ≤ 2*(tail : Int) → clear true (window line j) (window rows j) = true) :
    evolve highLife (2+tail) (seed line rows) (2+(tail : Int),(tail : Int)) = false := by
  exact trace_forbidden true 13121355872 highLifeMasks highLifeTrace tail (by change 30 ≤ _; omega) line rows agrees
    (fun j lo hi => quiet j (by omega) (by omega))

private theorem wordLine_reads (word i : Nat) : wordLine word ((i : Int)-2) = word.testBit i := by
  simp only [wordLine,if_pos (show -2 ≤ (i : Int)-2 by omega),
    show (((i : Int)-2+2).toNat) = i by omega]

private theorem extendedWord_reads (word length i : Nat) (before : i < length) :
    wordLine (word ||| 2^length) ((i : Int)-2) = word.testBit i := by
  rw [wordLine_reads,Nat.testBit_or,Nat.testBit_two_pow_of_ne (by omega : length ≠ i),Bool.or_false]

/-- A common rejected prefix can hide distinct count signatures under
    the two-column second-clearance restriction. -/
theorem life_secondCut_collision (rows : Int → Row)
    (left : ∀ j, 0 ≤ j → j ≤ 8 → clear false (window (wordLine 783) j) (window rows j) = true)
    (right : ∀ j, 0 ≤ j → j ≤ 8 → clear false (window (wordLine (783 ||| 2^11)) j) (window rows j) = true) :
    verticalCount (wordLine 783) 9 ≠ verticalCount (wordLine (783 ||| 2^11)) 9 ∧
    evolve life 6 (seed (wordLine 783) rows) (6,4) = evolve life 6 (seed (wordLine (783 ||| 2^11)) rows) (6,4) := by
  have a := life_clearance_obstruction 4 (by decide) (wordLine 783) rows (fun i _ => wordLine_reads 783 i) left
  have b := life_clearance_obstruction 4 (by decide) (wordLine (783 ||| 2^11)) rows (extendedWord_reads 783 11) right
  exact ⟨by decide +kernel,a.trans b.symm⟩

theorem highLife_secondCut_collision (rows : Int → Row)
    (left : ∀ j, 0 ≤ j → j ≤ 30 → clear true (window (wordLine 13121355872) j) (window rows j) = true)
    (right : ∀ j, 0 ≤ j → j ≤ 30 → clear true (window (wordLine (13121355872 ||| 2^34)) j) (window rows j) = true) :
    verticalCount (wordLine 13121355872) 31 ≠ verticalCount (wordLine (13121355872 ||| 2^34)) 31 ∧
    evolve highLife 17 (seed (wordLine 13121355872) rows) (17,15) =
      evolve highLife 17 (seed (wordLine (13121355872 ||| 2^34)) rows) (17,15) := by
  have a := highLife_clearance_obstruction 15 (by decide) (wordLine 13121355872) rows (fun i _ => wordLine_reads 13121355872 i) left
  have b := highLife_clearance_obstruction 15 (by decide) (wordLine (13121355872 ||| 2^34)) rows (extendedWord_reads 13121355872 34) right
  exact ⟨by decide +kernel,a.trans b.symm⟩

end CVLab.CausalColumnSeam.SecondCut
