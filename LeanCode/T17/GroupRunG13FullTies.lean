import T17.SpeedTiesReplay
import T17.GroupRunFlagWord
import T17.GroupRunG13FullBase

/-! C17. A contiguous piece of the replacement forest for group 13. -/
namespace T17.GroupRun.G13.Full
open Trees Grouped V34Batch
noncomputable section
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

open T17.Speed
def orbit : Orbit.Guide :=
  ⟨[⟨71,9,true⟩, ⟨98,10,true⟩, ⟨88,22,true⟩, ⟨89,22,false⟩, ⟨70,8,false⟩, ⟨21,22,false⟩, ⟨29,9,true⟩, ⟨33,7,false⟩, ⟨18,22,true⟩, ⟨22,23,false⟩, ⟨46,7,true⟩, ⟨74,23,true⟩, ⟨73,7,true⟩, ⟨135,24,false⟩, ⟨89,16,true⟩, ⟨88,16,false⟩, ⟨115,24,true⟩, ⟨18,17,false⟩, ⟨22,19,false⟩, ⟨33,10,false⟩], [
    ⟨⟨12595121259610395305412609,12595121259610395305412609⟩,[60, 96, 86, 87, 59, 6, 12, 32, 4, 10, 45, 69, 62, 117, 87, 86, 107, 4, 10, 32]⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem orbit_ok : Orbit.Ready data orbit := by
  unfold Orbit.Ready
  decide +kernel


end
end T17.GroupRun.G13.Full
