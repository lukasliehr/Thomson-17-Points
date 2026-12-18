import T17.SpeedTiesReplay
import T17.GroupRunFlagWord
import T17.GroupRunG03FullBase

/-! C17. A contiguous piece of the replacement forest for group 3. -/
namespace T17.GroupRun.G03.Full.Second
open Trees Grouped V34Batch
noncomputable section
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

open T17.Speed
def orbit : Orbit.Guide :=
  ⟨[⟨60,8,false⟩, ⟨12,7,false⟩, ⟨35,19,false⟩, ⟨73,7,true⟩, ⟨81,8,true⟩, ⟨70,8,false⟩, ⟨81,4,true⟩, ⟨70,7,false⟩, ⟨67,24,true⟩, ⟨69,24,true⟩, ⟨74,19,true⟩, ⟨35,25,true⟩, ⟨102,5,true⟩], [
    ⟨⟨12595121259610395305412609,12595121259610395305412609⟩,[71, 29, 35, 62, 81, 59, 81, 59, 76, 74, 69, 35, 102]⟩,
    ⟨⟨17511026076764724510558475,17511026076764724510558475⟩,[45, 122, 31, 70, 50, 73, 50, 73, 69, 67, 76, 31, 0]⟩,
    ⟨⟨15010613766870067137710440,15010613766870067137710440⟩,[46, 106, 31, 59, 50, 62, 50, 62, 74, 76, 67, 31, 0]⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem orbit_ok : Orbit.Ready data orbit := by
  unfold Orbit.Ready
  decide +kernel


end
end T17.GroupRun.G03.Full.Second
