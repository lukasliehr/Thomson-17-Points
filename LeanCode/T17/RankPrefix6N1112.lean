import T17.RankSlice
import T17.RankPrefix6N640
import T17.RankWindow6N640Q800
import T17.RankWindow6N800Q960
import T17.RankWindow6N960Q1112

/-! Composed rank proof for deficit 6, first 1112 blocks. -/
namespace T17.Rank.Fast.Prefix6N1112
open T17.Screen5
set_option maxHeartbeats 0
set_option maxRecDepth 80000
set_option Elab.async false
private theorem initial : Slice Keys6.before (keysOf Keys6.after) 0 640 := by
  rw [Slice,Nat.sub_zero,List.drop_zero]
  exact Prefix6N640.rank
theorem through : Slice Keys6.before (keysOf Keys6.after) 0 1112 :=
  (Slice.append (Slice.append initial Window6N640Q800.rank (by decide) (by decide)) (Slice.append Window6N800Q960.rank Window6N960Q1112.rank (by decide) (by decide)) (by decide) (by decide))
theorem rank : Pass (Keys6.before.take 1112) (keysOf Keys6.after) :=
  through.prefix
theorem extend (h : Pass (Keys6.before.drop 1112) (keysOf Keys6.after)) :
    Pass Keys6.before (keysOf Keys6.after) := through.extend h
end T17.Rank.Fast.Prefix6N1112
#print axioms T17.Rank.Fast.Prefix6N1112.rank
