import T17.PackedGuardBatch
import T17.PackedFastPilot

namespace T17.PilotE31
open T17.Labels T17.Trees
set_option maxHeartbeats 30000000
set_option maxRecDepth 16000
set_option Elab.async false

noncomputable def job : Fast.Job := ⟨0x6261210126100224106266626216622002110262620122666602505000666620226660000262206101066461022202026206512272260110066206260012662016260262,by decide +kernel⟩

noncomputable def c : Fast.Catalog := ⟨V34Batch.colData,job.word⟩

theorem cs : c.table.Sound job.grid := job.table_sound

theorem marked : Pilot.Fits false ((patterns false)[31]?.getD 0) job.cell := by
  unfold Pilot.Fits
  decide +kernel

end T17.PilotE31
