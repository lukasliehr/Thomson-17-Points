import T17.SpeedOrbitReplay
import T17.GroupRunFlagWord
import T17.GroupRunG20FullBase

/-! C17. A contiguous piece of the replacement forest for group 20. -/
namespace T17.GroupRun.G20.Full
open Trees Grouped V34Batch
noncomputable section
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

open T17.Speed
def orbit : Orbit.Guide :=
  ⟨[⟨70,7,false⟩, ⟨83,20,true⟩, ⟨46,7,false⟩, ⟨81,3,true⟩, ⟨81,5,true⟩, ⟨83,29,true⟩, ⟨71,8,false⟩, ⟨28,23,false⟩, ⟨127,3,false⟩, ⟨74,22,false⟩], [
    ⟨⟨12595121259610395305412609,12595121259610395305412609⟩,[59, 83, 45, 81, 81, 83, 60, 11, 127, 69]⟩,
    ⟨⟨19646631468483712053975500,19646631468483712053975500⟩,[33, 31, 73, 35, 35, 31, 71, 28, 0, 74]⟩,
    ⟨⟨12505123306031947852323214,12505123306031947852323214⟩,[32, 31, 62, 35, 35, 31, 60, 11, 0, 69]⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem orbit_ok : Orbit.Ready data orbit := by
  unfold Orbit.Ready
  decide +kernel


end
end T17.GroupRun.G20.Full
