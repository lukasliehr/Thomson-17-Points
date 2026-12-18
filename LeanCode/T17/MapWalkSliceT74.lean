import T17.MapWalkDash
import T17.MapWalkSlice74

/-! Original block 74, with 2 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active74 : List ℕ := [0x300000000]
theorem clip74_0 : secondTest 87 (rows74.getD 0 0) 81612767265 12884901888 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim74 : trimmed high74 kept74 active74 := by
  intro i hi
  have he : i < 1 := hi
  interval_cases i
  · exact clip74_0

end T17.Maps.Walk
