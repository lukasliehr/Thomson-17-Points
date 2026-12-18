import T17.MapWalkBlocks
/-! Original block 1, with 6 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept1 : List ℕ := [0x0, 0x0, 0x0, 0x0, 0x4000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x8000000000000000000000000000000, 0x1800004800000000000000000000000]
theorem veto1_0 : veto 128 (rows1.getD 0 0) 0 = true := by decide +kernel
theorem veto1_1 : veto 128 (rows1.getD 1 0) 0 = true := by decide +kernel
theorem veto1_2 : veto 128 (rows1.getD 2 0) 0 = true := by decide +kernel
theorem veto1_3 : veto 128 (rows1.getD 3 0) 0 = true := by decide +kernel
theorem veto1_4 : veto 128 (rows1.getD 4 0) 1125899906842624 = true := by decide +kernel
theorem veto1_5 : veto 128 (rows1.getD 5 0) 0 = true := by decide +kernel
theorem veto1_6 : veto 128 (rows1.getD 6 0) 0 = true := by decide +kernel
theorem veto1_7 : veto 128 (rows1.getD 7 0) 0 = true := by decide +kernel
theorem veto1_8 : veto 128 (rows1.getD 8 0) 0 = true := by decide +kernel
theorem veto1_9 : veto 128 (rows1.getD 9 0) 0 = true := by decide +kernel
theorem veto1_10 : veto 128 (rows1.getD 10 0) 0 = true := by decide +kernel
theorem veto1_11 : veto 128 (rows1.getD 11 0) 0 = true := by decide +kernel
theorem veto1_12 : veto 128 (rows1.getD 12 0) 0 = true := by decide +kernel
theorem veto1_13 : veto 128 (rows1.getD 13 0) 0 = true := by decide +kernel
theorem veto1_14 : veto 128 (rows1.getD 14 0) 10633823966279326983230456482242756608 = true := by decide +kernel
theorem veto1_15 : veto 128 (rows1.getD 15 0) 1993842350204105123545229761368293376 = true := by decide +kernel

theorem served1 : Served high1 kept1 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto1_0
  · exact veto1_1
  · exact veto1_2
  · exact veto1_3
  · exact veto1_4
  · exact veto1_5
  · exact veto1_6
  · exact veto1_7
  · exact veto1_8
  · exact veto1_9
  · exact veto1_10
  · exact veto1_11
  · exact veto1_12
  · exact veto1_13
  · exact veto1_14
  · exact veto1_15

end T17.Maps.Walk
