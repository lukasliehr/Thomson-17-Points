import T17.TreeV35
import T17.PackedFastPilot

namespace T17.PilotV35
open T17.Labels

def job : Fast.Job := ⟨slots, by decide +kernel⟩

set_option maxHeartbeats 4000000 in
theorem marked : Pilot.Fits true ((patterns true)[35]?.getD 0) job.cell := by
  unfold Pilot.Fits
  decide +kernel

end T17.PilotV35

namespace T17.Pilot
open T17.Labels T17.PilotV35

theorem v35_direct {Y : Config} {s : ℕ} {m : ℝ}
    (ha : admissible Y) (hu : energy Y ≤ U) (hc : capped Y) (he : Upper Y s)
    (hi : (patterns true)[35]? = some s) (h : hasMark Y true s m)
    (hlo : pilotFloor true ≤ m) (hhi : m ≤ 65/100) : False :=
  Fast.direct job prices boxes ha hu hc he h hlo hhi
    (by simpa only [hi, Option.getD_some] using marked)

end T17.Pilot
