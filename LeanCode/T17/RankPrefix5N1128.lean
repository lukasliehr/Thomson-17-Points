import T17.RankSlice
import T17.RankPrefix5N640
import T17.RankWindow5N640Q800
import T17.RankWindow5N800Q960
import T17.RankWindow5N960Q1120
import T17.RankWindow5N1120Q1128

/-! Composed rank proof for deficit 5, first 1128 blocks. -/
namespace T17.Rank.Fast.Prefix5N1128
open T17.Screen5
set_option maxHeartbeats 0
set_option maxRecDepth 80000
set_option Elab.async false
private theorem initial : Slice Keys5.before (keysOf Keys5.after) 0 640 := by
  rw [Slice,Nat.sub_zero,List.drop_zero]
  exact Prefix5N640.rank
theorem through : Slice Keys5.before (keysOf Keys5.after) 0 1128 :=
  (Slice.append (Slice.append initial Window5N640Q800.rank (by decide) (by decide)) (Slice.append Window5N800Q960.rank (Slice.append Window5N960Q1120.rank Window5N1120Q1128.rank (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
theorem rank : Pass (Keys5.before.take 1128) (keysOf Keys5.after) :=
  through.prefix
theorem extend (h : Pass (Keys5.before.drop 1128) (keysOf Keys5.after)) :
    Pass Keys5.before (keysOf Keys5.after) := through.extend h
end T17.Rank.Fast.Prefix5N1128
#print axioms T17.Rank.Fast.Prefix5N1128.rank
