import T17.SpeedE39
import T17.PackedFastPilot

namespace T17.PilotE39
open T17.Labels T17.Trees
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

noncomputable def job : Fast.Job := ⟨0x6261210126100224106266626216622002110262610112666602505000666620226660000262206101066460022201016206402272260110066206260012662016260264,by decide +kernel⟩
noncomputable def c : Fast.Catalog := ⟨V34Batch.colData,job.word⟩
theorem cs : c.table.Sound job.grid := job.table_sound
theorem marked : Pilot.Fits false ((patterns false)[39]?.getD 0) job.cell := by
  unfold Pilot.Fits
  decide +kernel
end T17.PilotE39
