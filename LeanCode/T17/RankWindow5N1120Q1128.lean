import T17.RankSlice
import T17.ScreenKeys5
import T17.RankD5R1120

/-! Rank projection from deficit 5 blocks [1120, 1128) to 52 forwarded keys. -/
namespace T17.Rank.Fast.Window5N1120Q1128
open T17.Screen5
set_option maxHeartbeats 0
set_option maxRecDepth 80000
set_option Elab.async false
def before := K5R1120.before
def after := K5R1120.keep
theorem pass : Pass before after :=
  K5R1120.verified
theorem rank : Slice Keys5.before (keysOf Keys5.after) 1120 1128 :=
  slice before after pass Keys5.before Keys5.after 1120 1128 325 1 28 52
    (by decide +kernel) (by decide +kernel)
end T17.Rank.Fast.Window5N1120Q1128
