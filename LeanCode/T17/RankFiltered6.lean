import T17.ScreenChain
import T17.RankFiltered
import T17.RankFilteredKeys6
import T17.RankFilteredPrior6P1112N0Q80
import T17.RankFilteredPrior6P1112N80Q160
import T17.RankFilteredPrior6P1112N160Q240
import T17.RankFilteredPrior6P1112N240Q320
import T17.RankFilteredPrior6P1112N320Q400
import T17.RankFilteredPrior6P1112N400Q409
import T17.RankFilteredTake6N409Q425
import T17.RankFilteredTake6N425Q441
import T17.RankFilteredTake6N441Q457
import T17.RankFilteredTake6N457Q473
import T17.RankFilteredTake6N473Q489
import T17.RankFilteredTake6N489Q505
import T17.RankFilteredTake6N505Q521
import T17.RankFilteredTake6N521Q537
import T17.RankFilteredTake6N537Q553
import T17.RankFilteredTake6N553Q569
import T17.RankFilteredTake6N569Q585
import T17.RankFilteredTake6N585Q601
import T17.RankFilteredTake6N601Q607

namespace T17.Rank.Filtered.D6
open T17.Screen5 T17.Rank.Fast
set_option maxRecDepth 48000
set_option maxHeartbeats 0
set_option Elab.async false
theorem through : Slice before (keysOf Keys6.after) 0 607 :=
  (Slice.append (Slice.append (Slice.append (Slice.append T17.Rank.Filtered.D6.Prior6P1112N0Q80.used T17.Rank.Filtered.D6.Prior6P1112N80Q160.used (by decide) (by decide)) (Slice.append T17.Rank.Filtered.D6.Prior6P1112N160Q240.used T17.Rank.Filtered.D6.Prior6P1112N240Q320.used (by decide) (by decide)) (by decide) (by decide)) (Slice.append (Slice.append T17.Rank.Filtered.D6.Prior6P1112N320Q400.used T17.Rank.Filtered.D6.Prior6P1112N400Q409.used (by decide) (by decide)) (Slice.append T17.Rank.Fast.Take6N409Q425.used (Slice.append T17.Rank.Fast.Take6N425Q441.used T17.Rank.Fast.Take6N441Q457.used (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (Slice.append (Slice.append (Slice.append T17.Rank.Fast.Take6N457Q473.used T17.Rank.Fast.Take6N473Q489.used (by decide) (by decide)) (Slice.append T17.Rank.Fast.Take6N489Q505.used (Slice.append T17.Rank.Fast.Take6N505Q521.used T17.Rank.Fast.Take6N521Q537.used (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (Slice.append (Slice.append T17.Rank.Fast.Take6N537Q553.used T17.Rank.Fast.Take6N553Q569.used (by decide) (by decide)) (Slice.append T17.Rank.Fast.Take6N569Q585.used (Slice.append T17.Rank.Fast.Take6N585Q601.used T17.Rank.Fast.Take6N601Q607.used (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide))
theorem pass : RankPass before Keys6.after :=
  through.final (by decide +kernel)
end T17.Rank.Filtered.D6
#print axioms T17.Rank.Filtered.D6.pass
