import T17.RankFrontier
import T17.RankBind30
import T17.RankBind31
import T17.RankBind32
import T17.RankBind33
import T17.RankBind50
import T17.RankBind51
import T17.RankBind52
import T17.RankBind53
import T17.RankBind60
import T17.RankBind61
import T17.RankBind62
import T17.RankBind63

/-!
# The three histogram inequalities of Section 10
All twelve triple types and all 30 radial tests are discharged. The graph
traversal and later screen membership are independent finite problems.
-/
namespace T17.Rank

theorem checked : Checked :=
  ⟨⟨H3.proved0,H3.proved1,H3.proved2,H3.proved3⟩,
   ⟨H5.proved0,H5.proved1,H5.proved2,H5.proved3⟩,
   ⟨H6.proved0,H6.proved1,H6.proved2,H6.proved3⟩⟩

theorem histograms {Y : Config} (ha : admissible Y) (hs : stationary Y)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.734)
    (hd : Counts.Degrees Y) (hl : commonLimit Y) (hg : shortGap Y)
    {g : ℕ} {p : Equiv.Perm Label} (hr : Maps.Realizes Y g p) : Maps.Hist (Y ∘ p) g :=
  histogram_all checked ha hs hc hd hl hg hr

end T17.Rank
#print axioms T17.Rank.histograms

