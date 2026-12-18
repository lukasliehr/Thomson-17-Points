import T17.SpeedE17
import T17.PackedFastPilot

namespace T17.PilotE17
open T17.Labels T17.Trees
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

noncomputable def job : Fast.Job := ⟨0x6262410146200225206266616116622002210161610011666601404100666620226660001262206101066260022201016206202272260220066116260022662026161265,by decide +kernel⟩
noncomputable def c : Fast.Catalog := ⟨V34Batch.colData,job.word⟩
theorem cs : c.table.Sound job.grid := job.table_sound
theorem marked : Pilot.Fits false ((patterns false)[17]?.getD 0) job.cell := by
  unfold Pilot.Fits
  decide +kernel
end T17.PilotE17
