import T17.RankSlice
import T17.ScreenKeys6
import T17.RankD6R800
import T17.RankD6R808
import T17.RankD6R816
import T17.RankD6R824
import T17.RankD6R832
import T17.RankD6R840
import T17.RankD6R848
import T17.RankD6R856
import T17.RankD6R864
import T17.RankD6R872
import T17.RankD6R880
import T17.RankD6R888
import T17.RankD6R896
import T17.RankD6R904
import T17.RankD6R912
import T17.RankD6R920
import T17.RankD6R928
import T17.RankD6R936
import T17.RankD6R944
import T17.RankD6R952

/-! Rank projection from deficit 6 blocks [800, 960) to 3436 forwarded keys. -/
namespace T17.Rank.Fast.Window6N800Q960
open T17.Screen5
set_option maxHeartbeats 0
set_option maxRecDepth 80000
set_option Elab.async false
def before := ((((K6R800.before ++ K6R808.before) ++ (K6R816.before ++ (K6R824.before ++ K6R832.before))) ++ ((K6R840.before ++ K6R848.before) ++ (K6R856.before ++ (K6R864.before ++ K6R872.before)))) ++ (((K6R880.before ++ K6R888.before) ++ (K6R896.before ++ (K6R904.before ++ K6R912.before))) ++ ((K6R920.before ++ K6R928.before) ++ (K6R936.before ++ (K6R944.before ++ K6R952.before)))))
def after := ((((K6R800.keep ++ K6R808.keep) ++ (K6R816.keep ++ (K6R824.keep ++ K6R832.keep))) ++ ((K6R840.keep ++ K6R848.keep) ++ (K6R856.keep ++ (K6R864.keep ++ K6R872.keep)))) ++ (((K6R880.keep ++ K6R888.keep) ++ (K6R896.keep ++ (K6R904.keep ++ K6R912.keep))) ++ ((K6R920.keep ++ K6R928.keep) ++ (K6R936.keep ++ (K6R944.keep ++ K6R952.keep)))))
theorem pass : Pass before after :=
  (Pass.append (Pass.append (Pass.append (Pass.append K6R800.verified K6R808.verified) (Pass.append K6R816.verified (Pass.append K6R824.verified K6R832.verified))) (Pass.append (Pass.append K6R840.verified K6R848.verified) (Pass.append K6R856.verified (Pass.append K6R864.verified K6R872.verified)))) (Pass.append (Pass.append (Pass.append K6R880.verified K6R888.verified) (Pass.append K6R896.verified (Pass.append K6R904.verified K6R912.verified))) (Pass.append (Pass.append K6R920.verified K6R928.verified) (Pass.append K6R936.verified (Pass.append K6R944.verified K6R952.verified)))))
theorem rank : Slice Keys6.before (keysOf Keys6.after) 800 960 :=
  slice before after pass Keys6.before Keys6.after 800 960 229 37 69 3436
    (by decide +kernel) (by decide +kernel)
end T17.Rank.Fast.Window6N800Q960
