import T17.SpeedE22
import T17.PackedFastPilot

namespace T17.PilotE22
open T17.Labels T17.Trees
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

noncomputable def job : Fast.Job := ⟨0x6262520246100224206266616116622002110161610011666601204010666620226661000262206101066460022201016206202272260220066116260022662026161265,by decide +kernel⟩
noncomputable def c : Fast.Catalog := ⟨V34Batch.colData,job.word⟩
theorem cs : c.table.Sound job.grid := job.table_sound
theorem marked : Pilot.Fits false ((patterns false)[22]?.getD 0) job.cell := by
  unfold Pilot.Fits
  decide +kernel
end T17.PilotE22
