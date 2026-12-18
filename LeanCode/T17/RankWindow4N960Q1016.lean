import T17.RankSlice
import T17.ScreenKeys4
import T17.RankD4R960
import T17.RankD4R968
import T17.RankD4R976
import T17.RankD4R984
import T17.RankD4R992
import T17.RankD4R1000
import T17.RankD4R1008

/-! Rank projection from deficit 4 blocks [960, 1016) to 1901 forwarded keys. -/
namespace T17.Rank.Fast.Window4N960Q1016
open T17.Screen5
set_option maxHeartbeats 0
set_option maxRecDepth 80000
set_option Elab.async false
def before := ((K4R960.before ++ (K4R968.before ++ K4R976.before)) ++ ((K4R984.before ++ K4R992.before) ++ (K4R1000.before ++ K4R1008.before)))
def after := ((K4R960.keep ++ (K4R968.keep ++ K4R976.keep)) ++ ((K4R984.keep ++ K4R992.keep) ++ (K4R1000.keep ++ K4R1008.keep)))
theorem pass : Pass before after :=
  (Pass.append (Pass.append K4R960.verified (Pass.append K4R968.verified K4R976.verified)) (Pass.append (Pass.append K4R984.verified K4R992.verified) (Pass.append K4R1000.verified K4R1008.verified)))
theorem rank : Slice Keys4.before (keysOf Keys4.after) 960 1016 :=
  slice before after pass Keys4.before Keys4.after 960 1016 204 21 67 1901
    (by decide +kernel) (by decide +kernel)
end T17.Rank.Fast.Window4N960Q1016
