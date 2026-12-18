import T17.RankSlice
import T17.ScreenKeys6
import T17.RankD6R320
import T17.RankD6R328
import T17.RankD6R336
import T17.RankD6R344
import T17.RankD6R352
import T17.RankD6R360
import T17.RankD6R368
import T17.RankD6R376
import T17.RankD6R384
import T17.RankD6R392
import T17.RankD6R400
import T17.RankD6R408
import T17.RankD6R416
import T17.RankD6R424
import T17.RankD6R432
import T17.RankD6R440
import T17.RankD6R448
import T17.RankD6R456
import T17.RankD6R464
import T17.RankD6R472

/-! Rank projection from deficit 6 blocks [320, 480) to 2887 forwarded keys. -/
namespace T17.Rank.Fast.Window6N320Q480
open T17.Screen5
set_option maxHeartbeats 0
set_option maxRecDepth 80000
set_option Elab.async false
def before := ((((K6R320.before ++ K6R328.before) ++ (K6R336.before ++ (K6R344.before ++ K6R352.before))) ++ ((K6R360.before ++ K6R368.before) ++ (K6R376.before ++ (K6R384.before ++ K6R392.before)))) ++ (((K6R400.before ++ K6R408.before) ++ (K6R416.before ++ (K6R424.before ++ K6R432.before))) ++ ((K6R440.before ++ K6R448.before) ++ (K6R456.before ++ (K6R464.before ++ K6R472.before)))))
def after := ((((K6R320.keep ++ K6R328.keep) ++ (K6R336.keep ++ (K6R344.keep ++ K6R352.keep))) ++ ((K6R360.keep ++ K6R368.keep) ++ (K6R376.keep ++ (K6R384.keep ++ K6R392.keep)))) ++ (((K6R400.keep ++ K6R408.keep) ++ (K6R416.keep ++ (K6R424.keep ++ K6R432.keep))) ++ ((K6R440.keep ++ K6R448.keep) ++ (K6R456.keep ++ (K6R464.keep ++ K6R472.keep)))))
theorem pass : Pass before after :=
  (Pass.append (Pass.append (Pass.append (Pass.append K6R320.verified K6R328.verified) (Pass.append K6R336.verified (Pass.append K6R344.verified K6R352.verified))) (Pass.append (Pass.append K6R360.verified K6R368.verified) (Pass.append K6R376.verified (Pass.append K6R384.verified K6R392.verified)))) (Pass.append (Pass.append (Pass.append K6R400.verified K6R408.verified) (Pass.append K6R416.verified (Pass.append K6R424.verified K6R432.verified))) (Pass.append (Pass.append K6R440.verified K6R448.verified) (Pass.append K6R456.verified (Pass.append K6R464.verified K6R472.verified)))))
theorem rank : Slice Keys6.before (keysOf Keys6.after) 320 480 :=
  slice before after pass Keys6.before Keys6.after 320 480 113 31 68 2887
    (by decide +kernel) (by decide +kernel)
end T17.Rank.Fast.Window6N320Q480
