import T17.ScreenChain
import T17.RankFiltered
import T17.RankFilteredKeys0
import T17.RankFilteredPrior0P3N0Q2

namespace T17.Rank.Filtered.D0
open T17.Screen5 T17.Rank.Fast
set_option maxRecDepth 48000
set_option maxHeartbeats 0
set_option Elab.async false
theorem through : Slice before (keysOf Keys0.after) 0 2 :=
  T17.Rank.Filtered.D0.Prior0P3N0Q2.used
theorem pass : RankPass before Keys0.after :=
  through.final (by decide +kernel)
end T17.Rank.Filtered.D0
#print axioms T17.Rank.Filtered.D0.pass
