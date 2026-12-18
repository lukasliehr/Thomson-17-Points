import T17.SpeedOrbitReplay
import T17.GroupRunFlagWord
import T17.GroupRunG02FullBase

/-! C17. A contiguous piece of the replacement forest for group 2. -/
namespace T17.GroupRun.G02.Full
open Trees Grouped V34Batch
noncomputable section
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

open T17.Speed
def orbit : Orbit.Guide :=
  ⟨[⟨83,23,true⟩, ⟨70,7,false⟩, ⟨71,8,true⟩, ⟨83,19,true⟩, ⟨81,8,false⟩, ⟨126,24,true⟩, ⟨81,7,false⟩, ⟨74,28,true⟩, ⟨71,9,true⟩, ⟨74,19,true⟩], [
    ⟨⟨12595121259610395305412609,12595121259610395305412609⟩,[83, 59, 60, 83, 81, 133, 81, 69, 60, 69]⟩,
    ⟨⟨19646631468483712053975500,19646631468483712053975500⟩,[31, 33, 71, 31, 35, 10, 35, 74, 71, 74]⟩,
    ⟨⟨12505123306031947852323214,12505123306031947852323214⟩,[31, 32, 60, 31, 35, 22, 35, 69, 60, 69]⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem orbit_ok : Orbit.Ready data orbit := by
  unfold Orbit.Ready
  decide +kernel


end
end T17.GroupRun.G02.Full
