import T17.SpeedV32
import T17.PackedGuardBatch
import T17.PackedFastPilot

namespace T17.PilotV32
open T17.Labels T17.Trees
set_option maxHeartbeats 30000000
set_option maxRecDepth 16000
set_option Elab.async false

noncomputable def job : Fast.Job := ⟨0x6262530356100222206266616126622004120161610011666601202011666620226661100262206202066560022101016106202242260320066116160032662026161168,by decide +kernel⟩

noncomputable def c : Fast.Catalog := ⟨V34Batch.colData,job.word⟩

theorem cs : c.table.Sound job.grid := job.table_sound

theorem marked : Pilot.Fits true ((patterns true)[32]?.getD 0) job.cell := by
  unfold Pilot.Fits
  decide +kernel

end T17.PilotV32
