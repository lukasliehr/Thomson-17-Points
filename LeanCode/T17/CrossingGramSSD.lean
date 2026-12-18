import T17.CrossingBernSSD
import T17.BernBox

namespace T17.Bern.CrossSSD

set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem cone_ok : ConeOK box negDet scale ⟨383,734⟩ ⟨383,734⟩ ⟨330,621⟩ := by
  unfold ConeOK
  decide +kernel

theorem gram_valid : GramValid box slack ⟨383,734⟩ ⟨383,734⟩ ⟨330,621⟩ :=
  Sign.on_gram sign cone_ok

end T17.Bern.CrossSSD
