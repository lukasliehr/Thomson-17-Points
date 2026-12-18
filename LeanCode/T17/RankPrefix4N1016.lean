import T17.RankSlice
import T17.RankPrefix4N640
import T17.RankWindow4N640Q800
import T17.RankWindow4N800Q960
import T17.RankWindow4N960Q1016

/-! Composed rank proof for deficit 4, first 1016 blocks. -/
namespace T17.Rank.Fast.Prefix4N1016
open T17.Screen5
set_option maxHeartbeats 0
set_option maxRecDepth 80000
set_option Elab.async false
private theorem initial : Slice Keys4.before (keysOf Keys4.after) 0 640 := by
  rw [Slice,Nat.sub_zero,List.drop_zero]
  exact Prefix4N640.rank
theorem through : Slice Keys4.before (keysOf Keys4.after) 0 1016 :=
  (Slice.append (Slice.append initial Window4N640Q800.rank (by decide) (by decide)) (Slice.append Window4N800Q960.rank Window4N960Q1016.rank (by decide) (by decide)) (by decide) (by decide))
theorem rank : Pass (Keys4.before.take 1016) (keysOf Keys4.after) :=
  through.prefix
theorem extend (h : Pass (Keys4.before.drop 1016) (keysOf Keys4.after)) :
    Pass Keys4.before (keysOf Keys4.after) := through.extend h
end T17.Rank.Fast.Prefix4N1016
#print axioms T17.Rank.Fast.Prefix4N1016.rank
