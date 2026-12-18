import T17.RankSlice
import T17.ScreenKeys5
import T17.RankD5R640
import T17.RankD5R648
import T17.RankD5R656
import T17.RankD5R664
import T17.RankD5R672
import T17.RankD5R680
import T17.RankD5R688
import T17.RankD5R696
import T17.RankD5R704
import T17.RankD5R712
import T17.RankD5R720
import T17.RankD5R728
import T17.RankD5R736
import T17.RankD5R744
import T17.RankD5R752
import T17.RankD5R760
import T17.RankD5R768
import T17.RankD5R776
import T17.RankD5R784
import T17.RankD5R792

/-! Rank projection from deficit 5 blocks [640, 800) to 2098 forwarded keys. -/
namespace T17.Rank.Fast.Window5N640Q800
open T17.Screen5
set_option maxHeartbeats 0
set_option maxRecDepth 80000
set_option Elab.async false
def before := ((((K5R640.before ++ K5R648.before) ++ (K5R656.before ++ (K5R664.before ++ K5R672.before))) ++ ((K5R680.before ++ K5R688.before) ++ (K5R696.before ++ (K5R704.before ++ K5R712.before)))) ++ (((K5R720.before ++ K5R728.before) ++ (K5R736.before ++ (K5R744.before ++ K5R752.before))) ++ ((K5R760.before ++ K5R768.before) ++ (K5R776.before ++ (K5R784.before ++ K5R792.before)))))
def after := ((((K5R640.keep ++ K5R648.keep) ++ (K5R656.keep ++ (K5R664.keep ++ K5R672.keep))) ++ ((K5R680.keep ++ K5R688.keep) ++ (K5R696.keep ++ (K5R704.keep ++ K5R712.keep)))) ++ (((K5R720.keep ++ K5R728.keep) ++ (K5R736.keep ++ (K5R744.keep ++ K5R752.keep))) ++ ((K5R760.keep ++ K5R768.keep) ++ (K5R776.keep ++ (K5R784.keep ++ K5R792.keep)))))
theorem pass : Pass before after :=
  (Pass.append (Pass.append (Pass.append (Pass.append K5R640.verified K5R648.verified) (Pass.append K5R656.verified (Pass.append K5R664.verified K5R672.verified))) (Pass.append (Pass.append K5R680.verified K5R688.verified) (Pass.append K5R696.verified (Pass.append K5R704.verified K5R712.verified)))) (Pass.append (Pass.append (Pass.append K5R720.verified K5R728.verified) (Pass.append K5R736.verified (Pass.append K5R744.verified K5R752.verified))) (Pass.append (Pass.append K5R760.verified K5R768.verified) (Pass.append K5R776.verified (Pass.append K5R784.verified K5R792.verified)))))
theorem rank : Slice Keys5.before (keysOf Keys5.after) 640 800 :=
  slice before after pass Keys5.before Keys5.after 640 800 178 23 37 2098
    (by decide +kernel) (by decide +kernel)
end T17.Rank.Fast.Window5N640Q800
