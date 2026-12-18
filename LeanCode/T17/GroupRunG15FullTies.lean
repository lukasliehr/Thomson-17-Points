import T17.SpeedTiesReplay
import T17.GroupRunFlagWord
import T17.GroupRunG15FullBase

/-! C17. A contiguous piece of the replacement forest for group 15. -/
namespace T17.GroupRun.G15.Full
open Trees Grouped V34Batch
noncomputable section
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

open T17.Speed
def orbit : Orbit.Guide :=
  ⟨[⟨32,9,true⟩, ⟨70,8,false⟩, ⟨97,22,true⟩, ⟨77,22,true⟩, ⟨46,7,true⟩, ⟨73,7,true⟩, ⟨75,23,true⟩, ⟨18,23,true⟩, ⟨135,24,true⟩, ⟨135,23,true⟩], [
    ⟨⟨12595121259610395305412609,12595121259610395305412609⟩,[33, 59, 95, 68, 45, 62, 61, 4, 117, 117]⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem orbit_ok : Orbit.Ready data orbit := by
  unfold Orbit.Ready
  decide +kernel


end
end T17.GroupRun.G15.Full
