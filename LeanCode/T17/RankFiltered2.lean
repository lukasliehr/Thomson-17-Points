import T17.ScreenChain
import T17.RankFiltered
import T17.RankFilteredKeys2
import T17.RankFilteredPrior2P738N0Q80
import T17.RankFilteredPrior2P738N80Q160
import T17.RankFilteredPrior2P738N160Q240
import T17.RankFilteredPrior2P738N240Q320
import T17.RankFilteredPrior2P738N320Q400
import T17.RankFilteredPrior2P738N400Q480
import T17.RankFilteredPrior2P738N480Q543

namespace T17.Rank.Filtered.D2
open T17.Screen5 T17.Rank.Fast
set_option maxRecDepth 48000
set_option maxHeartbeats 0
set_option Elab.async false
theorem through : Slice before (keysOf Keys2.after) 0 543 :=
  (Slice.append (Slice.append T17.Rank.Filtered.D2.Prior2P738N0Q80.used (Slice.append T17.Rank.Filtered.D2.Prior2P738N80Q160.used T17.Rank.Filtered.D2.Prior2P738N160Q240.used (by decide) (by decide)) (by decide) (by decide)) (Slice.append (Slice.append T17.Rank.Filtered.D2.Prior2P738N240Q320.used T17.Rank.Filtered.D2.Prior2P738N320Q400.used (by decide) (by decide)) (Slice.append T17.Rank.Filtered.D2.Prior2P738N400Q480.used T17.Rank.Filtered.D2.Prior2P738N480Q543.used (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
theorem pass : RankPass before Keys2.after :=
  through.final (by decide +kernel)
end T17.Rank.Filtered.D2
#print axioms T17.Rank.Filtered.D2.pass
