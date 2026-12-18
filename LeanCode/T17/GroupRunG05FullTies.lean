import T17.SpeedTiesReplay
import T17.GroupRunFlagWord
import T17.GroupRunG05FullBase

/-! C17. A contiguous piece of the replacement forest for group 5. -/
namespace T17.GroupRun.G05.Full
open Trees Grouped V34Batch
noncomputable section
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

open T17.Speed
def orbit : Orbit.Guide :=
  ⟨[⟨42,9,true⟩, ⟨94,9,false⟩, ⟨33,9,false⟩, ⟨71,9,true⟩, ⟨39,23,false⟩, ⟨74,22,true⟩, ⟨97,23,true⟩, ⟨76,23,true⟩, ⟨46,7,true⟩, ⟨130,24,false⟩, ⟨70,8,false⟩, ⟨18,23,false⟩, ⟨70,7,false⟩, ⟨57,22,false⟩, ⟨16,22,false⟩, ⟨73,8,true⟩, ⟨17,8,false⟩, ⟨20,8,true⟩, ⟨135,24,false⟩, ⟨57,17,false⟩], [
    ⟨⟨12595121259610395305412609,12595121259610395305412609⟩,[40, 91, 32, 60, 36, 69, 95, 67, 45, 128, 59, 4, 59, 51, 1, 62, 2, 5, 117, 51]⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem orbit_ok : Orbit.Ready data orbit := by
  unfold Orbit.Ready
  decide +kernel


end
end T17.GroupRun.G05.Full
