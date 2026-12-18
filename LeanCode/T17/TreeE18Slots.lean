import T17.SpeedE18
import T17.PackedFastPilot

namespace T17.PilotE18
open T17.Labels T17.Trees
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

noncomputable def job : Fast.Job := ⟨0x6262420256200225206266616116622002210161610011666601402101666620226660101262206101066260022201016206202272260320066116260032662026161265,by decide +kernel⟩
noncomputable def c : Fast.Catalog := ⟨V34Batch.colData,job.word⟩
theorem cs : c.table.Sound job.grid := job.table_sound
theorem marked : Pilot.Fits false ((patterns false)[18]?.getD 0) job.cell := by
  unfold Pilot.Fits
  decide +kernel
end T17.PilotE18
