import T17.SpeedTiesReplay
import T17.GroupRunFlagWord
import T17.GroupRunG09FullBase

/-! C17. A contiguous piece of the replacement forest for group 9. -/
namespace T17.GroupRun.G09.Full
open Trees Grouped V34Batch
noncomputable section
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

open T17.Speed
def orbit : Orbit.Guide :=
  ⟨[⟨90,10,true⟩, ⟨44,9,true⟩, ⟨16,22,false⟩, ⟨112,9,false⟩, ⟨70,8,true⟩, ⟨125,9,false⟩, ⟨73,8,false⟩, ⟨132,9,true⟩, ⟨89,22,true⟩, ⟨18,23,false⟩, ⟨114,22,false⟩, ⟨76,23,false⟩, ⟨135,23,false⟩, ⟨74,22,true⟩, ⟨33,7,true⟩, ⟨71,8,true⟩, ⟨115,23,true⟩, ⟨88,16,false⟩, ⟨73,11,false⟩, ⟨74,17,false⟩], [
    ⟨⟨12595121259610395305412609,12595121259610395305412609⟩,[84, 38, 1, 110, 59, 101, 62, 119, 87, 4, 108, 67, 117, 69, 32, 60, 107, 86, 62, 69]⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem orbit_ok : Orbit.Ready data orbit := by
  unfold Orbit.Ready
  decide +kernel


end
end T17.GroupRun.G09.Full
