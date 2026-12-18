import T17.ScreenChain
import T17.RankFiltered
import T17.RankFilteredKeys1
import T17.RankFilteredPrior1P58N0Q52

namespace T17.Rank.Filtered.D1
open T17.Screen5 T17.Rank.Fast
set_option maxRecDepth 48000
set_option maxHeartbeats 0
set_option Elab.async false
theorem through : Slice before (keysOf Keys1.after) 0 52 :=
  T17.Rank.Filtered.D1.Prior1P58N0Q52.used
theorem pass : RankPass before Keys1.after :=
  through.final (by decide +kernel)
end T17.Rank.Filtered.D1
#print axioms T17.Rank.Filtered.D1.pass
