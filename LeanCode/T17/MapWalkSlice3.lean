import T17.MapWalkBlocks
/-! Original block 3, with 10 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept3 : List ℕ := [0x800800004000000000c8010000000000, 0x40005, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
theorem veto3_0 : veto 128 (rows3.getD 0 0) 170182721855144550981337928179757613056 = true := by decide +kernel
theorem veto3_1 : veto 128 (rows3.getD 1 0) 262149 = true := by decide +kernel
theorem veto3_2 : veto 128 (rows3.getD 2 0) 0 = true := by decide +kernel
theorem veto3_3 : veto 128 (rows3.getD 3 0) 0 = true := by decide +kernel
theorem veto3_4 : veto 128 (rows3.getD 4 0) 0 = true := by decide +kernel
theorem veto3_5 : veto 128 (rows3.getD 5 0) 0 = true := by decide +kernel
theorem veto3_6 : veto 128 (rows3.getD 6 0) 0 = true := by decide +kernel
theorem veto3_7 : veto 128 (rows3.getD 7 0) 0 = true := by decide +kernel
theorem veto3_8 : veto 128 (rows3.getD 8 0) 0 = true := by decide +kernel
theorem veto3_9 : veto 128 (rows3.getD 9 0) 0 = true := by decide +kernel
theorem veto3_10 : veto 128 (rows3.getD 10 0) 0 = true := by decide +kernel
theorem veto3_11 : veto 128 (rows3.getD 11 0) 0 = true := by decide +kernel
theorem veto3_12 : veto 128 (rows3.getD 12 0) 0 = true := by decide +kernel
theorem veto3_13 : veto 128 (rows3.getD 13 0) 0 = true := by decide +kernel
theorem veto3_14 : veto 128 (rows3.getD 14 0) 0 = true := by decide +kernel
theorem veto3_15 : veto 128 (rows3.getD 15 0) 0 = true := by decide +kernel

theorem served3 : Served high3 kept3 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto3_0
  · exact veto3_1
  · exact veto3_2
  · exact veto3_3
  · exact veto3_4
  · exact veto3_5
  · exact veto3_6
  · exact veto3_7
  · exact veto3_8
  · exact veto3_9
  · exact veto3_10
  · exact veto3_11
  · exact veto3_12
  · exact veto3_13
  · exact veto3_14
  · exact veto3_15

end T17.Maps.Walk
