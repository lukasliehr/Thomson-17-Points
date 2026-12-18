import T17.RankSlice
import T17.ScreenKeys5
import T17.RankD5R960
import T17.RankD5R968
import T17.RankD5R976
import T17.RankD5R984
import T17.RankD5R992
import T17.RankD5R1000
import T17.RankD5R1008
import T17.RankD5R1016
import T17.RankD5R1024
import T17.RankD5R1032
import T17.RankD5R1040
import T17.RankD5R1048
import T17.RankD5R1056
import T17.RankD5R1064
import T17.RankD5R1072
import T17.RankD5R1080
import T17.RankD5R1088
import T17.RankD5R1096
import T17.RankD5R1104
import T17.RankD5R1112

/-! Rank projection from deficit 5 blocks [960, 1120) to 5167 forwarded keys. -/
namespace T17.Rank.Fast.Window5N960Q1120
open T17.Screen5
set_option maxHeartbeats 0
set_option maxRecDepth 80000
set_option Elab.async false
def before := ((((K5R960.before ++ K5R968.before) ++ (K5R976.before ++ (K5R984.before ++ K5R992.before))) ++ ((K5R1000.before ++ K5R1008.before) ++ (K5R1016.before ++ (K5R1024.before ++ K5R1032.before)))) ++ (((K5R1040.before ++ K5R1048.before) ++ (K5R1056.before ++ (K5R1064.before ++ K5R1072.before))) ++ ((K5R1080.before ++ K5R1088.before) ++ (K5R1096.before ++ (K5R1104.before ++ K5R1112.before)))))
def after := ((((K5R960.keep ++ K5R968.keep) ++ (K5R976.keep ++ (K5R984.keep ++ K5R992.keep))) ++ ((K5R1000.keep ++ K5R1008.keep) ++ (K5R1016.keep ++ (K5R1024.keep ++ K5R1032.keep)))) ++ (((K5R1040.keep ++ K5R1048.keep) ++ (K5R1056.keep ++ (K5R1064.keep ++ K5R1072.keep))) ++ ((K5R1080.keep ++ K5R1088.keep) ++ (K5R1096.keep ++ (K5R1104.keep ++ K5R1112.keep)))))
theorem pass : Pass before after :=
  (Pass.append (Pass.append (Pass.append (Pass.append K5R960.verified K5R968.verified) (Pass.append K5R976.verified (Pass.append K5R984.verified K5R992.verified))) (Pass.append (Pass.append K5R1000.verified K5R1008.verified) (Pass.append K5R1016.verified (Pass.append K5R1024.verified K5R1032.verified)))) (Pass.append (Pass.append (Pass.append K5R1040.verified K5R1048.verified) (Pass.append K5R1056.verified (Pass.append K5R1064.verified K5R1072.verified))) (Pass.append (Pass.append K5R1080.verified K5R1088.verified) (Pass.append K5R1096.verified (Pass.append K5R1104.verified K5R1112.verified)))))
theorem rank : Slice Keys5.before (keysOf Keys5.after) 960 1120 :=
  slice before after pass Keys5.before Keys5.after 960 1120 271 55 45 5167
    (by decide +kernel) (by decide +kernel)
end T17.Rank.Fast.Window5N960Q1120
