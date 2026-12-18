import T17.SpeedOrbitReplay
import T17.GroupRunFlagWord
import T17.GroupRunG10FullBase

/-! C17. A contiguous piece of the replacement forest for group 10. -/
namespace T17.GroupRun.G10.Full
open Trees Grouped V34Batch
noncomputable section
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

open T17.Speed
def orbit : Orbit.Guide :=
  ⟨[⟨74,23,false⟩, ⟨131,7,true⟩, ⟨74,21,false⟩, ⟨71,4,false⟩, ⟨71,8,false⟩, ⟨35,7,false⟩, ⟨81,7,true⟩, ⟨122,5,true⟩, ⟨74,25,false⟩, ⟨71,9,false⟩], [
    ⟨⟨12595121259610395305412609,12595121259610395305412609⟩,[69, 131, 69, 60, 60, 35, 81, 106, 69, 60]⟩,
    ⟨⟨19646631468483712053975500,19646631468483712053975500⟩,[74, 102, 74, 71, 71, 81, 35, 122, 74, 71]⟩,
    ⟨⟨12505123306031947852323214,12505123306031947852323214⟩,[69, 102, 69, 60, 60, 81, 35, 106, 69, 60]⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem orbit_ok : Orbit.Ready data orbit := by
  unfold Orbit.Ready
  decide +kernel


end
end T17.GroupRun.G10.Full
