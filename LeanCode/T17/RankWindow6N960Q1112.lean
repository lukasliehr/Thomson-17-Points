import T17.RankSlice
import T17.ScreenKeys6
import T17.RankD6R960
import T17.RankD6R968
import T17.RankD6R976
import T17.RankD6R984
import T17.RankD6R992
import T17.RankD6R1000
import T17.RankD6R1008
import T17.RankD6R1016
import T17.RankD6R1024
import T17.RankD6R1032
import T17.RankD6R1040
import T17.RankD6R1048
import T17.RankD6R1056
import T17.RankD6R1064
import T17.RankD6R1072
import T17.RankD6R1080
import T17.RankD6R1088
import T17.RankD6R1096
import T17.RankD6R1104

/-! Rank projection from deficit 6 blocks [960, 1112) to 2253 forwarded keys. -/
namespace T17.Rank.Fast.Window6N960Q1112
open T17.Screen5
set_option maxHeartbeats 0
set_option maxRecDepth 80000
set_option Elab.async false
def before := ((((K6R960.before ++ K6R968.before) ++ (K6R976.before ++ K6R984.before)) ++ ((K6R992.before ++ K6R1000.before) ++ (K6R1008.before ++ (K6R1016.before ++ K6R1024.before)))) ++ (((K6R1032.before ++ K6R1040.before) ++ (K6R1048.before ++ (K6R1056.before ++ K6R1064.before))) ++ ((K6R1072.before ++ K6R1080.before) ++ (K6R1088.before ++ (K6R1096.before ++ K6R1104.before)))))
def after := ((((K6R960.keep ++ K6R968.keep) ++ (K6R976.keep ++ K6R984.keep)) ++ ((K6R992.keep ++ K6R1000.keep) ++ (K6R1008.keep ++ (K6R1016.keep ++ K6R1024.keep)))) ++ (((K6R1032.keep ++ K6R1040.keep) ++ (K6R1048.keep ++ (K6R1056.keep ++ K6R1064.keep))) ++ ((K6R1072.keep ++ K6R1080.keep) ++ (K6R1088.keep ++ (K6R1096.keep ++ K6R1104.keep)))))
theorem pass : Pass before after :=
  (Pass.append (Pass.append (Pass.append (Pass.append K6R960.verified K6R968.verified) (Pass.append K6R976.verified K6R984.verified)) (Pass.append (Pass.append K6R992.verified K6R1000.verified) (Pass.append K6R1008.verified (Pass.append K6R1016.verified K6R1024.verified)))) (Pass.append (Pass.append (Pass.append K6R1032.verified K6R1040.verified) (Pass.append K6R1048.verified (Pass.append K6R1056.verified K6R1064.verified))) (Pass.append (Pass.append K6R1072.verified K6R1080.verified) (Pass.append K6R1088.verified (Pass.append K6R1096.verified K6R1104.verified)))))
theorem rank : Slice Keys6.before (keysOf Keys6.after) 960 1112 :=
  slice before after pass Keys6.before Keys6.after 960 1112 265 24 49 2253
    (by decide +kernel) (by decide +kernel)
end T17.Rank.Fast.Window6N960Q1112
