import T17.MapWalkBlocks
/-! Original block 74, with 6 rows retained from 87.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept74 : List ℕ := [0x1300800021]
theorem veto74_0 : veto 87 (rows74.getD 0 0) 81612767265 = true := by decide +kernel

theorem served74 : Served high74 kept74 := by
  intro i hi
  have he : i < 1 := hi
  interval_cases i
  · exact veto74_0

end T17.Maps.Walk
