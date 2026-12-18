import T17.PackedGuardBatch
import T17.PackedFastPilot

namespace T17.PilotV28
open T17.Labels T17.Trees
set_option maxHeartbeats 30000000
set_option maxRecDepth 16000
set_option Elab.async false

noncomputable def job : Fast.Job := ⟨0x6261420256200222106266616126622005220161610011666601402001666621226660110262206202066560022101016106202222260330066116160032662036161168,by decide +kernel⟩

noncomputable def c : Fast.Catalog := ⟨V34Batch.colData,job.word⟩

theorem cs : c.table.Sound job.grid := job.table_sound

theorem marked : Pilot.Fits true ((patterns true)[28]?.getD 0) job.cell := by
  unfold Pilot.Fits
  decide +kernel

end T17.PilotV28
