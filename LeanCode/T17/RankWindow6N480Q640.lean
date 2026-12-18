import T17.RankSlice
import T17.ScreenKeys6
import T17.RankD6R480
import T17.RankD6R488
import T17.RankD6R496
import T17.RankD6R504
import T17.RankD6R512
import T17.RankD6R520
import T17.RankD6R528
import T17.RankD6R536
import T17.RankD6R544
import T17.RankD6R552
import T17.RankD6R560
import T17.RankD6R568
import T17.RankD6R576
import T17.RankD6R584
import T17.RankD6R592
import T17.RankD6R600
import T17.RankD6R608
import T17.RankD6R616
import T17.RankD6R624
import T17.RankD6R632

/-! Rank projection from deficit 6 blocks [480, 640) to 3148 forwarded keys. -/
namespace T17.Rank.Fast.Window6N480Q640
open T17.Screen5
set_option maxHeartbeats 0
set_option maxRecDepth 80000
set_option Elab.async false
def before := ((((K6R480.before ++ K6R488.before) ++ (K6R496.before ++ (K6R504.before ++ K6R512.before))) ++ ((K6R520.before ++ K6R528.before) ++ (K6R536.before ++ (K6R544.before ++ K6R552.before)))) ++ (((K6R560.before ++ K6R568.before) ++ (K6R576.before ++ (K6R584.before ++ K6R592.before))) ++ ((K6R600.before ++ K6R608.before) ++ (K6R616.before ++ (K6R624.before ++ K6R632.before)))))
def after := ((((K6R480.keep ++ K6R488.keep) ++ (K6R496.keep ++ (K6R504.keep ++ K6R512.keep))) ++ ((K6R520.keep ++ K6R528.keep) ++ (K6R536.keep ++ (K6R544.keep ++ K6R552.keep)))) ++ (((K6R560.keep ++ K6R568.keep) ++ (K6R576.keep ++ (K6R584.keep ++ K6R592.keep))) ++ ((K6R600.keep ++ K6R608.keep) ++ (K6R616.keep ++ (K6R624.keep ++ K6R632.keep)))))
theorem pass : Pass before after :=
  (Pass.append (Pass.append (Pass.append (Pass.append K6R480.verified K6R488.verified) (Pass.append K6R496.verified (Pass.append K6R504.verified K6R512.verified))) (Pass.append (Pass.append K6R520.verified K6R528.verified) (Pass.append K6R536.verified (Pass.append K6R544.verified K6R552.verified)))) (Pass.append (Pass.append (Pass.append K6R560.verified K6R568.verified) (Pass.append K6R576.verified (Pass.append K6R584.verified K6R592.verified))) (Pass.append (Pass.append K6R600.verified K6R608.verified) (Pass.append K6R616.verified (Pass.append K6R624.verified K6R632.verified)))))
theorem rank : Slice Keys6.before (keysOf Keys6.after) 480 640 :=
  slice before after pass Keys6.before Keys6.after 480 640 143 34 75 3148
    (by decide +kernel) (by decide +kernel)
end T17.Rank.Fast.Window6N480Q640
