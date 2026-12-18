import T17.BernRankTriple50
import T17.BernBox
/-! The actual degree-24 comparison on the three-point Gram domain. -/
namespace T17.Bern.RankTriple50

set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem cone_ok : ConeOK box negDet scale ⟨-1000,330⟩ ⟨-1000,330⟩ ⟨-1000,330⟩ := by
  unfold ConeOK
  decide +kernel

theorem gram_valid : GramValid box slack ⟨-1000,330⟩ ⟨-1000,330⟩ ⟨-1000,330⟩ :=
  Sign.on_gram sign cone_ok

#print axioms gram_valid
end T17.Bern.RankTriple50
