import T17.SpeedE25
import T17.PackedFastPilot

namespace T17.PilotE25
open T17.Labels T17.Trees
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

noncomputable def job : Fast.Job := ⟨0x6261410146100222106266616126622002120161620021666601404000666620226660000262206202066561022202026216502272260110066106260012662016160262,by decide +kernel⟩
noncomputable def c : Fast.Catalog := ⟨V34Batch.colData,job.word⟩
theorem cs : c.table.Sound job.grid := job.table_sound
theorem marked : Pilot.Fits false ((patterns false)[25]?.getD 0) job.cell := by
  unfold Pilot.Fits
  decide +kernel
end T17.PilotE25
