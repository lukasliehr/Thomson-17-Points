import T17.CrossingBernSXX
import T17.BernBox

namespace T17.Bern.CrossSXX

set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem cone_ok : ConeOK box negDet scale ⟨383,734⟩ ⟨-1000,734⟩ ⟨-1000,734⟩ := by
  unfold ConeOK
  decide +kernel

theorem gram_valid : GramValid box slack ⟨383,734⟩ ⟨-1000,734⟩ ⟨-1000,734⟩ :=
  Sign.on_gram sign cone_ok

end T17.Bern.CrossSXX
