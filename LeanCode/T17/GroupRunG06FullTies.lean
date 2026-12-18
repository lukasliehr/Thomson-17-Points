import T17.SpeedTiesReplay
import T17.GroupRunFlagWord
import T17.GroupRunG06FullBase

/-! C17. A contiguous piece of the replacement forest for group 6. -/
namespace T17.GroupRun.G06.Full
open Trees Grouped V34Batch
noncomputable section
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

open T17.Speed
def orbit : Orbit.Guide :=
  ⟨[⟨39,22,true⟩, ⟨35,19,true⟩, ⟨60,8,false⟩, ⟨70,8,false⟩, ⟨45,8,false⟩, ⟨81,9,true⟩, ⟨69,23,false⟩, ⟨76,23,true⟩, ⟨35,26,true⟩, ⟨81,5,false⟩, ⟨73,8,true⟩, ⟨73,7,true⟩, ⟨107,23,false⟩], [
    ⟨⟨12595121259610395305412609,12595121259610395305412609⟩,[36, 35, 71, 59, 46, 81, 74, 67, 35, 81, 62, 62, 115]⟩,
    ⟨⟨17511026076764724510558475,17511026076764724510558475⟩,[1, 31, 45, 73, 60, 50, 67, 74, 31, 50, 70, 70, 28]⟩,
    ⟨⟨15010613766870067137710440,15010613766870067137710440⟩,[16, 31, 46, 62, 71, 50, 76, 69, 31, 50, 59, 59, 11]⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem orbit_ok : Orbit.Ready data orbit := by
  unfold Orbit.Ready
  decide +kernel


end
end T17.GroupRun.G06.Full
