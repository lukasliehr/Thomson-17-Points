import T17.RankSlice
import T17.ScreenKeys5
import T17.RankD5R800
import T17.RankD5R808
import T17.RankD5R816
import T17.RankD5R824
import T17.RankD5R832
import T17.RankD5R840
import T17.RankD5R848
import T17.RankD5R856
import T17.RankD5R864
import T17.RankD5R872
import T17.RankD5R880
import T17.RankD5R888
import T17.RankD5R896
import T17.RankD5R904
import T17.RankD5R912
import T17.RankD5R920
import T17.RankD5R928
import T17.RankD5R936
import T17.RankD5R944
import T17.RankD5R952

/-! Rank projection from deficit 5 blocks [800, 960) to 6838 forwarded keys. -/
namespace T17.Rank.Fast.Window5N800Q960
open T17.Screen5
set_option maxHeartbeats 0
set_option maxRecDepth 80000
set_option Elab.async false
def before := ((((K5R800.before ++ K5R808.before) ++ (K5R816.before ++ (K5R824.before ++ K5R832.before))) ++ ((K5R840.before ++ K5R848.before) ++ (K5R856.before ++ (K5R864.before ++ K5R872.before)))) ++ (((K5R880.before ++ K5R888.before) ++ (K5R896.before ++ (K5R904.before ++ K5R912.before))) ++ ((K5R920.before ++ K5R928.before) ++ (K5R936.before ++ (K5R944.before ++ K5R952.before)))))
def after := ((((K5R800.keep ++ K5R808.keep) ++ (K5R816.keep ++ (K5R824.keep ++ K5R832.keep))) ++ ((K5R840.keep ++ K5R848.keep) ++ (K5R856.keep ++ (K5R864.keep ++ K5R872.keep)))) ++ (((K5R880.keep ++ K5R888.keep) ++ (K5R896.keep ++ (K5R904.keep ++ K5R912.keep))) ++ ((K5R920.keep ++ K5R928.keep) ++ (K5R936.keep ++ (K5R944.keep ++ K5R952.keep)))))
theorem pass : Pass before after :=
  (Pass.append (Pass.append (Pass.append (Pass.append K5R800.verified K5R808.verified) (Pass.append K5R816.verified (Pass.append K5R824.verified K5R832.verified))) (Pass.append (Pass.append K5R840.verified K5R848.verified) (Pass.append K5R856.verified (Pass.append K5R864.verified K5R872.verified)))) (Pass.append (Pass.append (Pass.append K5R880.verified K5R888.verified) (Pass.append K5R896.verified (Pass.append K5R904.verified K5R912.verified))) (Pass.append (Pass.append K5R920.verified K5R928.verified) (Pass.append K5R936.verified (Pass.append K5R944.verified K5R952.verified)))))
theorem rank : Slice Keys5.before (keysOf Keys5.after) 800 960 :=
  slice before after pass Keys5.before Keys5.after 800 960 200 72 23 6838
    (by decide +kernel) (by decide +kernel)
end T17.Rank.Fast.Window5N800Q960
