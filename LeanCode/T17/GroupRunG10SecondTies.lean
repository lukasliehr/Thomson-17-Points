import T17.SpeedTiesReplay
import T17.GroupRunFlagWord
import T17.GroupRunG10FullBase

/-! C17. A contiguous piece of the replacement forest for group 10. -/
namespace T17.GroupRun.G10.Full.Second
open Trees Grouped V34Batch
noncomputable section
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

open T17.Speed
def orbit : Orbit.Guide :=
  ⟨[⟨106,7,true⟩, ⟨33,6,true⟩, ⟨83,19,false⟩, ⟨31,20,true⟩, ⟨83,21,false⟩, ⟨131,6,false⟩, ⟨46,11,false⟩, ⟨81,7,true⟩, ⟨45,8,true⟩, ⟨90,12,false⟩, ⟨71,7,false⟩, ⟨28,22,true⟩, ⟨81,6,true⟩], [
    ⟨⟨12595121259610395305412609,12595121259610395305412609⟩,[122, 32, 83, 31, 83, 131, 45, 81, 46, 84, 60, 11, 81]⟩,
    ⟨⟨19646631468483712053975500,19646631468483712053975500⟩,[106, 70, 31, 83, 31, 102, 73, 35, 62, 44, 71, 28, 35]⟩,
    ⟨⟨12505123306031947852323214,12505123306031947852323214⟩,[122, 59, 31, 83, 31, 102, 62, 35, 73, 38, 60, 11, 35]⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem orbit_ok : Orbit.Ready data orbit := by
  unfold Orbit.Ready
  decide +kernel


end
end T17.GroupRun.G10.Full.Second
