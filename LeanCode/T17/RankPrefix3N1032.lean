import T17.RankSlice
import T17.RankPrefix3N640
import T17.RankWindow3N640Q800
import T17.RankWindow3N800Q960
import T17.RankWindow3N960Q1032

/-! Composed rank proof for deficit 3, first 1032 blocks. -/
namespace T17.Rank.Fast.Prefix3N1032
open T17.Screen5
set_option maxHeartbeats 0
set_option maxRecDepth 80000
set_option Elab.async false
private theorem initial : Slice Keys3.before (keysOf Keys3.after) 0 640 := by
  rw [Slice,Nat.sub_zero,List.drop_zero]
  exact Prefix3N640.rank
theorem through : Slice Keys3.before (keysOf Keys3.after) 0 1032 :=
  (Slice.append (Slice.append initial Window3N640Q800.rank (by decide) (by decide)) (Slice.append Window3N800Q960.rank Window3N960Q1032.rank (by decide) (by decide)) (by decide) (by decide))
theorem rank : Pass (Keys3.before.take 1032) (keysOf Keys3.after) :=
  through.prefix
theorem extend (h : Pass (Keys3.before.drop 1032) (keysOf Keys3.after)) :
    Pass Keys3.before (keysOf Keys3.after) := through.extend h
end T17.Rank.Fast.Prefix3N1032
#print axioms T17.Rank.Fast.Prefix3N1032.rank
