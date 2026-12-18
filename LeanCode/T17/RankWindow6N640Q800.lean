import T17.RankSlice
import T17.ScreenKeys6
import T17.RankD6R640
import T17.RankD6R648
import T17.RankD6R656
import T17.RankD6R664
import T17.RankD6R672
import T17.RankD6R680
import T17.RankD6R688
import T17.RankD6R696
import T17.RankD6R704
import T17.RankD6R712
import T17.RankD6R720
import T17.RankD6R728
import T17.RankD6R736
import T17.RankD6R744
import T17.RankD6R752
import T17.RankD6R760
import T17.RankD6R768
import T17.RankD6R776
import T17.RankD6R784
import T17.RankD6R792

/-! Rank projection from deficit 6 blocks [640, 800) to 5102 forwarded keys. -/
namespace T17.Rank.Fast.Window6N640Q800
open T17.Screen5
set_option maxHeartbeats 0
set_option maxRecDepth 80000
set_option Elab.async false
def before := ((((K6R640.before ++ K6R648.before) ++ (K6R656.before ++ (K6R664.before ++ K6R672.before))) ++ ((K6R680.before ++ K6R688.before) ++ (K6R696.before ++ (K6R704.before ++ K6R712.before)))) ++ (((K6R720.before ++ K6R728.before) ++ (K6R736.before ++ (K6R744.before ++ K6R752.before))) ++ ((K6R760.before ++ K6R768.before) ++ (K6R776.before ++ (K6R784.before ++ K6R792.before)))))
def after := ((((K6R640.keep ++ K6R648.keep) ++ (K6R656.keep ++ (K6R664.keep ++ K6R672.keep))) ++ ((K6R680.keep ++ K6R688.keep) ++ (K6R696.keep ++ (K6R704.keep ++ K6R712.keep)))) ++ (((K6R720.keep ++ K6R728.keep) ++ (K6R736.keep ++ (K6R744.keep ++ K6R752.keep))) ++ ((K6R760.keep ++ K6R768.keep) ++ (K6R776.keep ++ (K6R784.keep ++ K6R792.keep)))))
theorem pass : Pass before after :=
  (Pass.append (Pass.append (Pass.append (Pass.append K6R640.verified K6R648.verified) (Pass.append K6R656.verified (Pass.append K6R664.verified K6R672.verified))) (Pass.append (Pass.append K6R680.verified K6R688.verified) (Pass.append K6R696.verified (Pass.append K6R704.verified K6R712.verified)))) (Pass.append (Pass.append (Pass.append K6R720.verified K6R728.verified) (Pass.append K6R736.verified (Pass.append K6R744.verified K6R752.verified))) (Pass.append (Pass.append K6R760.verified K6R768.verified) (Pass.append K6R776.verified (Pass.append K6R784.verified K6R792.verified)))))
theorem rank : Slice Keys6.before (keysOf Keys6.after) 640 800 :=
  slice before after pass Keys6.before Keys6.after 640 800 176 54 55 5102
    (by decide +kernel) (by decide +kernel)
end T17.Rank.Fast.Window6N640Q800
