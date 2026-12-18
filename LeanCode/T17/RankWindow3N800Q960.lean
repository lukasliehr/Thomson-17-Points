import T17.RankSlice
import T17.ScreenKeys3
import T17.RankD3R800
import T17.RankD3R808
import T17.RankD3R816
import T17.RankD3R824
import T17.RankD3R832
import T17.RankD3R840
import T17.RankD3R848
import T17.RankD3R856
import T17.RankD3R864
import T17.RankD3R872
import T17.RankD3R880
import T17.RankD3R888
import T17.RankD3R896
import T17.RankD3R904
import T17.RankD3R912
import T17.RankD3R920
import T17.RankD3R928
import T17.RankD3R936
import T17.RankD3R944
import T17.RankD3R952

/-! Rank projection from deficit 3 blocks [800, 960) to 420 forwarded keys. -/
namespace T17.Rank.Fast.Window3N800Q960
open T17.Screen5
set_option maxHeartbeats 0
set_option maxRecDepth 80000
set_option Elab.async false
def before := ((((K3R800.before ++ K3R808.before) ++ (K3R816.before ++ (K3R824.before ++ K3R832.before))) ++ ((K3R840.before ++ K3R848.before) ++ (K3R856.before ++ (K3R864.before ++ K3R872.before)))) ++ (((K3R880.before ++ K3R888.before) ++ (K3R896.before ++ (K3R904.before ++ K3R912.before))) ++ ((K3R920.before ++ K3R928.before) ++ (K3R936.before ++ (K3R944.before ++ K3R952.before)))))
def after := ((((K3R800.keep ++ K3R808.keep) ++ (K3R816.keep ++ (K3R824.keep ++ K3R832.keep))) ++ ((K3R840.keep ++ K3R848.keep) ++ (K3R856.keep ++ (K3R864.keep ++ K3R872.keep)))) ++ (((K3R880.keep ++ K3R888.keep) ++ (K3R896.keep ++ (K3R904.keep ++ K3R912.keep))) ++ ((K3R920.keep ++ K3R928.keep) ++ (K3R936.keep ++ (K3R944.keep ++ K3R952.keep)))))
theorem pass : Pass before after :=
  (Pass.append (Pass.append (Pass.append (Pass.append K3R800.verified K3R808.verified) (Pass.append K3R816.verified (Pass.append K3R824.verified K3R832.verified))) (Pass.append (Pass.append K3R840.verified K3R848.verified) (Pass.append K3R856.verified (Pass.append K3R864.verified K3R872.verified)))) (Pass.append (Pass.append (Pass.append K3R880.verified K3R888.verified) (Pass.append K3R896.verified (Pass.append K3R904.verified K3R912.verified))) (Pass.append (Pass.append K3R920.verified K3R928.verified) (Pass.append K3R936.verified (Pass.append K3R944.verified K3R952.verified)))))
theorem rank : Slice Keys3.before (keysOf Keys3.after) 800 960 :=
  slice before after pass Keys3.before Keys3.after 800 960 214 6 93 420
    (by decide +kernel) (by decide +kernel)
end T17.Rank.Fast.Window3N800Q960
