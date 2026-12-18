import T17.RankSlice
import T17.RankPrefix6N320
import T17.RankWindow6N320Q480
import T17.RankWindow6N480Q640

/-! Composed rank proof for deficit 6, first 640 blocks. -/
namespace T17.Rank.Fast.Prefix6N640
open T17.Screen5
set_option maxHeartbeats 0
set_option maxRecDepth 80000
set_option Elab.async false
private theorem initial : Slice Keys6.before (keysOf Keys6.after) 0 320 := by
  rw [Slice,Nat.sub_zero,List.drop_zero]
  exact Prefix6N320.rank
theorem through : Slice Keys6.before (keysOf Keys6.after) 0 640 :=
  (Slice.append initial (Slice.append Window6N320Q480.rank Window6N480Q640.rank (by decide) (by decide)) (by decide) (by decide))
theorem rank : Pass (Keys6.before.take 640) (keysOf Keys6.after) :=
  through.prefix
theorem extend (h : Pass (Keys6.before.drop 640) (keysOf Keys6.after)) :
    Pass Keys6.before (keysOf Keys6.after) := through.extend h
end T17.Rank.Fast.Prefix6N640
#print axioms T17.Rank.Fast.Prefix6N640.rank
