import T17.SpeedTiesReplay
import T17.GroupRunFlagWord
import T17.GroupRunG14FullBase

/-! C17. A contiguous piece of the replacement forest for group 14. -/
namespace T17.GroupRun.G14.Full
open Trees Grouped V34Batch
noncomputable section
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

open T17.Speed
def orbit : Orbit.Guide :=
  ⟨[⟨35,18,true⟩, ⟨71,8,false⟩, ⟨70,7,false⟩, ⟨35,25,true⟩, ⟨127,4,true⟩, ⟨35,29,true⟩, ⟨16,23,false⟩, ⟨18,23,false⟩, ⟨75,23,true⟩, ⟨57,22,false⟩, ⟨73,7,false⟩, ⟨117,24,true⟩, ⟨4,18,true⟩], [
    ⟨⟨12595121259610395305412609,12595121259610395305412609⟩,[35, 60, 59, 35, 127, 35, 1, 4, 61, 51, 62, 135, 18]⟩,
    ⟨⟨17511026076764724510558475,17511026076764724510558475⟩,[31, 46, 73, 31, 120, 31, 36, 61, 4, 97, 70, 126, 75]⟩,
    ⟨⟨15010613766870067137710440,15010613766870067137710440⟩,[31, 45, 62, 31, 120, 31, 39, 75, 18, 95, 59, 133, 61]⟩]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem orbit_ok : Orbit.Ready data orbit := by
  unfold Orbit.Ready
  decide +kernel


end
end T17.GroupRun.G14.Full
