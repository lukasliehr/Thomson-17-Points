import T17.SpeedOrbitReplay
import T17.GroupRunFlagWord
import T17.GroupRunG03FullBase

/-! C17. A contiguous piece of the replacement forest for group 3. -/
namespace T17.GroupRun.G03.Full
open Trees Grouped V34Batch
noncomputable section
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

open T17.Speed
def orbit : Orbit.Guide :=
  ⟨[⟨60,7,false⟩, ⟨2,9,true⟩, ⟨59,8,true⟩, ⟨50,8,false⟩, ⟨125,8,true⟩, ⟨62,8,false⟩], [
    ⟨⟨12595121259610395305412609,12595121259610395305412609⟩,[71, 17, 70, 50, 101, 73]⟩,
    ⟨⟨17511026076764724510558475,17511026076764724510558475⟩,[45, 94, 62, 81, 13, 59]⟩,
    ⟨⟨15010613766870067137710440,15010613766870067137710440⟩,[46, 91, 73, 81, 26, 70]⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem orbit_ok : Orbit.Ready data orbit := by
  unfold Orbit.Ready
  decide +kernel


end
end T17.GroupRun.G03.Full
