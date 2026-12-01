import CVLab.QuietSeamTransferCompile

namespace CVLab.CausalColumnSeam.QuietProbe.RankTransfer

def repeatedRows (block : List MonitorRow) (stride : Nat) (origin : Nat) : Nat → List MonitorRow
  | 0 => []
  | count+1 => block.map (MonitorRow.translate origin) ++ repeatedRows block stride (origin+stride) count

theorem repeatedRows_append (block : List MonitorRow) (stride origin first last : Nat) :
    repeatedRows block stride origin (first+last) =
      repeatedRows block stride origin first ++ repeatedRows block stride (origin+stride*first) last := by
  induction first generalizing origin with
  | zero => simp [repeatedRows]
  | succ first ih =>
    rw [show (first+1)+last = (first+last)+1 by omega]
    simp only [repeatedRows,ih,List.append_assoc]
    have next : origin+stride+stride*first = origin+stride*(first+1) := by
      rw [Nat.mul_add,Nat.mul_one]
      omega
    rw [next]

/-- Compile a run of identical blocks at successive offsets. The two
    recursive halves reuse the same matrix, with a shift of its indices. -/
def repeatBlocks (matrix : RankTransfer) (stride count : Nat) : RankTransfer :=
  if _empty : count = 0 then identity else
    let half := count/2
    let shared := repeatBlocks matrix stride half
    let pair := multiply shared (shift (stride*half) shared)
    if count%2 = 0 then pair else multiply pair (shift (stride*(half+half)) matrix)
termination_by count
decreasing_by omega

theorem repeat_exact (block : List MonitorRow) (stride count origin : Nat) (input : RankMessage) :
    act (shift origin (repeatBlocks (compile block) stride count)) input = scanRanks input (repeatedRows block stride origin count) := by
  induction count using Nat.strongRecOn generalizing origin input with
  | ind count ih =>
    by_cases empty : count = 0
    · subst count
      rw [repeatBlocks,dif_pos rfl,shift_identity,act_identity]
      rfl
    · let half := count/2
      let shared := repeatBlocks (compile block) stride half
      let pair := multiply shared (shift (stride*half) shared)
      have below : half < count := by dsimp [half]; omega
      have halfCorrect := ih half below
      have pairCorrect (start : Nat) (message : RankMessage) :
          act (shift start pair) message = scanRanks message (repeatedRows block stride start (half+half)) := by
        unfold pair shared
        rw [shift_multiply,shift_add,act_multiply,halfCorrect,halfCorrect,repeatedRows_append,scanRanks_append]
        rw [Nat.add_comm (stride*half) start]
      rw [repeatBlocks,dif_neg empty]
      change act (shift origin (if count%2 = 0 then pair else multiply pair (shift (stride*(half+half)) (compile block)))) input = _
      by_cases even : count%2 = 0
      · rw [if_pos even,pairCorrect]
        have amount : half+half = count := by dsimp [half]; omega
        rw [amount]
      · rw [if_neg even,shift_multiply,shift_add,act_multiply,pairCorrect,shift_compile,act_compile]
        have amount : count = (half+half)+1 := by dsimp [half]; omega
        have expanded := repeatedRows_append block stride origin (half+half) 1
        rw [← amount] at expanded
        rw [expanded,scanRanks_append,repeatedRows]
        simp only [repeatedRows,List.append_nil,Nat.add_comm (stride*(half+half)) origin]

theorem repeat_keys (matrix : RankTransfer) (stride count : Nat) (zeroKeys : HasKeys matrix [0]) :
    HasKeys (repeatBlocks matrix stride count) [0] := by
  induction count using Nat.strongRecOn with
  | ind count ih =>
    rw [repeatBlocks]
    split
    · exact identity_keys _ List.mem_cons_self
    · rename_i positive
      have half := ih (count/2) (by omega)
      have shifted := shift_zero_keys (stride*(count/2)) _ half
      have pair := multiply_keys _ _ [0] half shifted
      dsimp only
      split
      · exact pair
      · exact multiply_keys _ _ [0] pair (shift_zero_keys _ _ zeroKeys)

/-- If the block has no positive keys, the repeated compiled transfer
    has at most one clause per entry even as the span grows. -/
theorem repeat_entry_bound (matrix : RankTransfer) (stride count : Nat) (zeroKeys : HasKeys matrix [0])
    (source target : SeamPair) : (entry (repeatBlocks matrix stride count) source target).length ≤ 1 := by
  have unique : (RankFunction.keys (entry (repeatBlocks matrix stride count) source target)).Nodup := by
    rw [repeatBlocks]
    split
    · exact identity_unique _ _
    · dsimp only
      split <;> exact multiply_unique _ _ _ _
  have count := nodup_length_of_subset _ [0] unique (repeat_keys matrix stride count zeroKeys source target)
  simpa only [RankFunction.keys,List.length_map,List.length_cons,List.length_nil] using count

end CVLab.CausalColumnSeam.QuietProbe.RankTransfer
