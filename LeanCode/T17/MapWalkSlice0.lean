import T17.MapWalkBlocks
/-! Original block 0, with 0 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept0 : List ℕ := [0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
theorem veto0_0 : veto 128 (rows0.getD 0 0) 0 = true := by decide +kernel
theorem veto0_1 : veto 128 (rows0.getD 1 0) 0 = true := by decide +kernel
theorem veto0_2 : veto 128 (rows0.getD 2 0) 0 = true := by decide +kernel
theorem veto0_3 : veto 128 (rows0.getD 3 0) 0 = true := by decide +kernel
theorem veto0_4 : veto 128 (rows0.getD 4 0) 0 = true := by decide +kernel
theorem veto0_5 : veto 128 (rows0.getD 5 0) 0 = true := by decide +kernel
theorem veto0_6 : veto 128 (rows0.getD 6 0) 0 = true := by decide +kernel
theorem veto0_7 : veto 128 (rows0.getD 7 0) 0 = true := by decide +kernel
theorem veto0_8 : veto 128 (rows0.getD 8 0) 0 = true := by decide +kernel
theorem veto0_9 : veto 128 (rows0.getD 9 0) 0 = true := by decide +kernel
theorem veto0_10 : veto 128 (rows0.getD 10 0) 0 = true := by decide +kernel
theorem veto0_11 : veto 128 (rows0.getD 11 0) 0 = true := by decide +kernel
theorem veto0_12 : veto 128 (rows0.getD 12 0) 0 = true := by decide +kernel
theorem veto0_13 : veto 128 (rows0.getD 13 0) 0 = true := by decide +kernel
theorem veto0_14 : veto 128 (rows0.getD 14 0) 0 = true := by decide +kernel
theorem veto0_15 : veto 128 (rows0.getD 15 0) 0 = true := by decide +kernel

theorem served0 : Served high0 kept0 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto0_0
  · exact veto0_1
  · exact veto0_2
  · exact veto0_3
  · exact veto0_4
  · exact veto0_5
  · exact veto0_6
  · exact veto0_7
  · exact veto0_8
  · exact veto0_9
  · exact veto0_10
  · exact veto0_11
  · exact veto0_12
  · exact veto0_13
  · exact veto0_14
  · exact veto0_15

end T17.Maps.Walk
