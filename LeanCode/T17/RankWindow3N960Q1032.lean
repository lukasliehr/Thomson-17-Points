import T17.RankSlice
import T17.ScreenKeys3
import T17.RankD3R960
import T17.RankD3R968
import T17.RankD3R976
import T17.RankD3R984
import T17.RankD3R992
import T17.RankD3R1000
import T17.RankD3R1008
import T17.RankD3R1016
import T17.RankD3R1024

/-! Rank projection from deficit 3 blocks [960, 1032) to 357 forwarded keys. -/
namespace T17.Rank.Fast.Window3N960Q1032
open T17.Screen5
set_option maxHeartbeats 0
set_option maxRecDepth 80000
set_option Elab.async false
def before := (((K3R960.before ++ K3R968.before) ++ (K3R976.before ++ K3R984.before)) ++ ((K3R992.before ++ K3R1000.before) ++ (K3R1008.before ++ (K3R1016.before ++ K3R1024.before))))
def after := (((K3R960.keep ++ K3R968.keep) ++ (K3R976.keep ++ K3R984.keep)) ++ ((K3R992.keep ++ K3R1000.keep) ++ (K3R1008.keep ++ (K3R1016.keep ++ K3R1024.keep))))
theorem pass : Pass before after :=
  (Pass.append (Pass.append (Pass.append K3R960.verified K3R968.verified) (Pass.append K3R976.verified K3R984.verified)) (Pass.append (Pass.append K3R992.verified K3R1000.verified) (Pass.append K3R1008.verified (Pass.append K3R1016.verified K3R1024.verified))))
theorem rank : Slice Keys3.before (keysOf Keys3.after) 960 1032 :=
  slice before after pass Keys3.before Keys3.after 960 1032 219 5 33 357
    (by decide +kernel) (by decide +kernel)
end T17.Rank.Fast.Window3N960Q1032
