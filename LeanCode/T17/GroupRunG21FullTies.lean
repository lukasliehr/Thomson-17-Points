import T17.SpeedTiesReplay
import T17.GroupRunFlagWord
import T17.GroupRunG21FullBase

/-! C17. A contiguous piece of the replacement forest for group 21. -/
namespace T17.GroupRun.G21.Full
open Trees Grouped V34Batch
noncomputable section
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

open T17.Speed
def orbit : Orbit.Guide :=
  ⟨[⟨73,9,true⟩, ⟨70,8,false⟩, ⟨74,22,true⟩, ⟨46,8,true⟩, ⟨33,7,false⟩, ⟨134,9,true⟩, ⟨135,23,false⟩, ⟨134,23,true⟩, ⟨115,23,true⟩, ⟨18,22,true⟩, ⟨71,7,false⟩, ⟨88,16,false⟩, ⟨74,18,true⟩], [
    ⟨⟨12595121259610395305412609,12595121259610395305412609⟩,[62, 59, 69, 45, 32, 116, 117, 116, 107, 4, 60, 86, 69]⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem orbit_ok : Orbit.Ready data orbit := by
  unfold Orbit.Ready
  decide +kernel


end
end T17.GroupRun.G21.Full
