import T17.RankSlice
import T17.ScreenKeys4
import T17.RankD4R640
import T17.RankD4R648
import T17.RankD4R656
import T17.RankD4R664
import T17.RankD4R672
import T17.RankD4R680
import T17.RankD4R688
import T17.RankD4R696
import T17.RankD4R704
import T17.RankD4R712
import T17.RankD4R720
import T17.RankD4R728
import T17.RankD4R736
import T17.RankD4R744
import T17.RankD4R752
import T17.RankD4R760
import T17.RankD4R768
import T17.RankD4R776
import T17.RankD4R784
import T17.RankD4R792

/-! Rank projection from deficit 4 blocks [640, 800) to 1180 forwarded keys. -/
namespace T17.Rank.Fast.Window4N640Q800
open T17.Screen5
set_option maxHeartbeats 0
set_option maxRecDepth 80000
set_option Elab.async false
def before := ((((K4R640.before ++ K4R648.before) ++ (K4R656.before ++ (K4R664.before ++ K4R672.before))) ++ ((K4R680.before ++ K4R688.before) ++ (K4R696.before ++ (K4R704.before ++ K4R712.before)))) ++ (((K4R720.before ++ K4R728.before) ++ (K4R736.before ++ (K4R744.before ++ K4R752.before))) ++ ((K4R760.before ++ K4R768.before) ++ (K4R776.before ++ (K4R784.before ++ K4R792.before)))))
def after := ((((K4R640.keep ++ K4R648.keep) ++ (K4R656.keep ++ (K4R664.keep ++ K4R672.keep))) ++ ((K4R680.keep ++ K4R688.keep) ++ (K4R696.keep ++ (K4R704.keep ++ K4R712.keep)))) ++ (((K4R720.keep ++ K4R728.keep) ++ (K4R736.keep ++ (K4R744.keep ++ K4R752.keep))) ++ ((K4R760.keep ++ K4R768.keep) ++ (K4R776.keep ++ (K4R784.keep ++ K4R792.keep)))))
theorem pass : Pass before after :=
  (Pass.append (Pass.append (Pass.append (Pass.append K4R640.verified K4R648.verified) (Pass.append K4R656.verified (Pass.append K4R664.verified K4R672.verified))) (Pass.append (Pass.append K4R680.verified K4R688.verified) (Pass.append K4R696.verified (Pass.append K4R704.verified K4R712.verified)))) (Pass.append (Pass.append (Pass.append K4R720.verified K4R728.verified) (Pass.append K4R736.verified (Pass.append K4R744.verified K4R752.verified))) (Pass.append (Pass.append K4R760.verified K4R768.verified) (Pass.append K4R776.verified (Pass.append K4R784.verified K4R792.verified)))))
theorem rank : Slice Keys4.before (keysOf Keys4.after) 640 800 :=
  slice before after pass Keys4.before Keys4.after 640 800 179 13 49 1180
    (by decide +kernel) (by decide +kernel)
end T17.Rank.Fast.Window4N640Q800
