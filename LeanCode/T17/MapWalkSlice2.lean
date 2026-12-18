import T17.MapWalkBlocks
/-! Original block 2, with 23 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept2 : List ℕ := [0x0, 0x0, 0x0, 0x0, 0x22001000, 0x6004100121801020000000000, 0x0, 0x40000000000000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0xc010000000000000000, 0x240000000000000000, 0x2d0000000000000000000000000]
theorem veto2_0 : veto 128 (rows2.getD 0 0) 0 = true := by decide +kernel
theorem veto2_1 : veto 128 (rows2.getD 1 0) 0 = true := by decide +kernel
theorem veto2_2 : veto 128 (rows2.getD 2 0) 0 = true := by decide +kernel
theorem veto2_3 : veto 128 (rows2.getD 3 0) 0 = true := by decide +kernel
theorem veto2_4 : veto 128 (rows2.getD 4 0) 570429440 = true := by decide +kernel
theorem veto2_5 : veto 128 (rows2.getD 5 0) 475447555597632035715301769216 = true := by decide +kernel
theorem veto2_6 : veto 128 (rows2.getD 6 0) 0 = true := by decide +kernel
theorem veto2_7 : veto 128 (rows2.getD 7 0) 1237940039285380274899124224 = true := by decide +kernel
theorem veto2_8 : veto 128 (rows2.getD 8 0) 0 = true := by decide +kernel
theorem veto2_9 : veto 128 (rows2.getD 9 0) 0 = true := by decide +kernel
theorem veto2_10 : veto 128 (rows2.getD 10 0) 0 = true := by decide +kernel
theorem veto2_11 : veto 128 (rows2.getD 11 0) 0 = true := by decide +kernel
theorem veto2_12 : veto 128 (rows2.getD 12 0) 0 = true := by decide +kernel
theorem veto2_13 : veto 128 (rows2.getD 13 0) 56686844538509452115968 = true := by decide +kernel
theorem veto2_14 : veto 128 (rows2.getD 14 0) 664082786653543858176 = true := by decide +kernel
theorem veto2_15 : veto 128 (rows2.getD 15 0) 57044277010270323067351644241920 = true := by decide +kernel

theorem served2 : Served high2 kept2 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto2_0
  · exact veto2_1
  · exact veto2_2
  · exact veto2_3
  · exact veto2_4
  · exact veto2_5
  · exact veto2_6
  · exact veto2_7
  · exact veto2_8
  · exact veto2_9
  · exact veto2_10
  · exact veto2_11
  · exact veto2_12
  · exact veto2_13
  · exact veto2_14
  · exact veto2_15

end T17.Maps.Walk
