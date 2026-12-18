import T17.SpeedOrbitReplay
import T17.GroupRunFlagWord
import T17.GroupRunG27FullBase

/-! C17. A contiguous piece of the replacement forest for group 27. -/
namespace T17.GroupRun.G27.Full
open Trees Grouped V34Batch
noncomputable section
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

open T17.Speed
def orbit : Orbit.Guide :=
  ⟨[⟨32,7,false⟩, ⟨83,29,true⟩, ⟨83,26,true⟩, ⟨127,4,true⟩, ⟨74,23,true⟩, ⟨41,12,false⟩, ⟨5,10,false⟩, ⟨131,3,false⟩, ⟨81,3,true⟩, ⟨10,19,false⟩], [
    ⟨⟨12595121259610395305412609,12595121259610395305412609⟩,[33, 83, 83, 127, 69, 43, 20, 131, 81, 22]⟩,
    ⟨⟨19646631468483712053975500,19646631468483712053975500⟩,[59, 31, 31, 0, 74, 85, 40, 102, 35, 126]⟩,
    ⟨⟨12505123306031947852323214,12505123306031947852323214⟩,[70, 31, 31, 0, 69, 82, 42, 102, 35, 133]⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem orbit_ok : Orbit.Ready data orbit := by
  unfold Orbit.Ready
  decide +kernel


end
end T17.GroupRun.G27.Full
