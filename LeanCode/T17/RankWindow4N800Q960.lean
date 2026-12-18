import T17.RankSlice
import T17.ScreenKeys4
import T17.RankD4R800
import T17.RankD4R808
import T17.RankD4R816
import T17.RankD4R824
import T17.RankD4R832
import T17.RankD4R840
import T17.RankD4R848
import T17.RankD4R856
import T17.RankD4R864
import T17.RankD4R872
import T17.RankD4R880
import T17.RankD4R888
import T17.RankD4R896
import T17.RankD4R904
import T17.RankD4R912
import T17.RankD4R920
import T17.RankD4R928
import T17.RankD4R936
import T17.RankD4R944
import T17.RankD4R952

/-! Rank projection from deficit 4 blocks [800, 960) to 1238 forwarded keys. -/
namespace T17.Rank.Fast.Window4N800Q960
open T17.Screen5
set_option maxHeartbeats 0
set_option maxRecDepth 80000
set_option Elab.async false
def before := ((((K4R800.before ++ K4R808.before) ++ (K4R816.before ++ (K4R824.before ++ K4R832.before))) ++ ((K4R840.before ++ K4R848.before) ++ (K4R856.before ++ (K4R864.before ++ K4R872.before)))) ++ (((K4R880.before ++ K4R888.before) ++ (K4R896.before ++ (K4R904.before ++ K4R912.before))) ++ ((K4R920.before ++ K4R928.before) ++ (K4R936.before ++ (K4R944.before ++ K4R952.before)))))
def after := ((((K4R800.keep ++ K4R808.keep) ++ (K4R816.keep ++ (K4R824.keep ++ K4R832.keep))) ++ ((K4R840.keep ++ K4R848.keep) ++ (K4R856.keep ++ (K4R864.keep ++ K4R872.keep)))) ++ (((K4R880.keep ++ K4R888.keep) ++ (K4R896.keep ++ (K4R904.keep ++ K4R912.keep))) ++ ((K4R920.keep ++ K4R928.keep) ++ (K4R936.keep ++ (K4R944.keep ++ K4R952.keep)))))
theorem pass : Pass before after :=
  (Pass.append (Pass.append (Pass.append (Pass.append K4R800.verified K4R808.verified) (Pass.append K4R816.verified (Pass.append K4R824.verified K4R832.verified))) (Pass.append (Pass.append K4R840.verified K4R848.verified) (Pass.append K4R856.verified (Pass.append K4R864.verified K4R872.verified)))) (Pass.append (Pass.append (Pass.append K4R880.verified K4R888.verified) (Pass.append K4R896.verified (Pass.append K4R904.verified K4R912.verified))) (Pass.append (Pass.append K4R920.verified K4R928.verified) (Pass.append K4R936.verified (Pass.append K4R944.verified K4R952.verified)))))
theorem rank : Slice Keys4.before (keysOf Keys4.after) 800 960 :=
  slice before after pass Keys4.before Keys4.after 800 960 191 14 77 1238
    (by decide +kernel) (by decide +kernel)
end T17.Rank.Fast.Window4N800Q960
