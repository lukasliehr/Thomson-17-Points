import T17.SpeedE42
import T17.PackedFastPilot

namespace T17.PilotE42
open T17.Labels T17.Trees
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

noncomputable def job : Fast.Job := ⟨0x6262530356100224206266616116622002110161610011666601202011666620226661100262206101066460022201016206402272260210066106260022662016160264,by decide +kernel⟩
noncomputable def c : Fast.Catalog := ⟨V34Batch.colData,job.word⟩
theorem cs : c.table.Sound job.grid := job.table_sound
theorem marked : Pilot.Fits false ((patterns false)[42]?.getD 0) job.cell := by
  unfold Pilot.Fits
  decide +kernel
end T17.PilotE42
