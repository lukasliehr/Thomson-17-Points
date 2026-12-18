import T17.RankSlice
import T17.ScreenKeys3
import T17.RankD3R640
import T17.RankD3R648
import T17.RankD3R656
import T17.RankD3R664
import T17.RankD3R672
import T17.RankD3R680
import T17.RankD3R688
import T17.RankD3R696
import T17.RankD3R704
import T17.RankD3R712
import T17.RankD3R720
import T17.RankD3R728
import T17.RankD3R736
import T17.RankD3R744
import T17.RankD3R752
import T17.RankD3R760
import T17.RankD3R768
import T17.RankD3R776
import T17.RankD3R784
import T17.RankD3R792

/-! Rank projection from deficit 3 blocks [640, 800) to 3096 forwarded keys. -/
namespace T17.Rank.Fast.Window3N640Q800
open T17.Screen5
set_option maxHeartbeats 0
set_option maxRecDepth 80000
set_option Elab.async false
def before := ((((K3R640.before ++ K3R648.before) ++ (K3R656.before ++ (K3R664.before ++ K3R672.before))) ++ ((K3R680.before ++ K3R688.before) ++ (K3R696.before ++ (K3R704.before ++ K3R712.before)))) ++ (((K3R720.before ++ K3R728.before) ++ (K3R736.before ++ (K3R744.before ++ K3R752.before))) ++ ((K3R760.before ++ K3R768.before) ++ (K3R776.before ++ (K3R784.before ++ K3R792.before)))))
def after := ((((K3R640.keep ++ K3R648.keep) ++ (K3R656.keep ++ (K3R664.keep ++ K3R672.keep))) ++ ((K3R680.keep ++ K3R688.keep) ++ (K3R696.keep ++ (K3R704.keep ++ K3R712.keep)))) ++ (((K3R720.keep ++ K3R728.keep) ++ (K3R736.keep ++ (K3R744.keep ++ K3R752.keep))) ++ ((K3R760.keep ++ K3R768.keep) ++ (K3R776.keep ++ (K3R784.keep ++ K3R792.keep)))))
theorem pass : Pass before after :=
  (Pass.append (Pass.append (Pass.append (Pass.append K3R640.verified K3R648.verified) (Pass.append K3R656.verified (Pass.append K3R664.verified K3R672.verified))) (Pass.append (Pass.append K3R680.verified K3R688.verified) (Pass.append K3R696.verified (Pass.append K3R704.verified K3R712.verified)))) (Pass.append (Pass.append (Pass.append K3R720.verified K3R728.verified) (Pass.append K3R736.verified (Pass.append K3R744.verified K3R752.verified))) (Pass.append (Pass.append K3R760.verified K3R768.verified) (Pass.append K3R776.verified (Pass.append K3R784.verified K3R792.verified)))))
theorem rank : Slice Keys3.before (keysOf Keys3.after) 640 800 :=
  slice before after pass Keys3.before Keys3.after 640 800 182 33 69 3096
    (by decide +kernel) (by decide +kernel)
end T17.Rank.Fast.Window3N640Q800
