import T17.MapWalkBlocks
/-! Original block 9, with 30 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept9 : List ℕ := [0x0, 0x0, 0x0, 0x0, 0x8000000000000000000000000000000, 0x1001900, 0x80000000000000000000, 0x0, 0x0, 0xc00000118c0000008400000000000, 0x1840000001000000000000000000, 0x40, 0x0, 0x0, 0x0, 0x460140000120144]
theorem veto9_0 : veto 128 (rows9.getD 0 0) 0 = true := by decide +kernel
theorem veto9_1 : veto 128 (rows9.getD 1 0) 0 = true := by decide +kernel
theorem veto9_2 : veto 128 (rows9.getD 2 0) 0 = true := by decide +kernel
theorem veto9_3 : veto 128 (rows9.getD 3 0) 0 = true := by decide +kernel
theorem veto9_4 : veto 128 (rows9.getD 4 0) 10633823966279326983230456482242756608 = true := by decide +kernel
theorem veto9_5 : veto 128 (rows9.getD 5 0) 16783616 = true := by decide +kernel
theorem veto9_6 : veto 128 (rows9.getD 6 0) 604462909807314587353088 = true := by decide +kernel
theorem veto9_7 : veto 128 (rows9.getD 7 0) 0 = true := by decide +kernel
theorem veto9_8 : veto 128 (rows9.getD 8 0) 0 = true := by decide +kernel
theorem veto9_9 : veto 128 (rows9.getD 9 0) 62307562641823855401495265307262976 = true := by decide +kernel
theorem veto9_10 : veto 128 (rows9.getD 10 0) 491848432893275374263590488899584 = true := by decide +kernel
theorem veto9_11 : veto 128 (rows9.getD 11 0) 64 = true := by decide +kernel
theorem veto9_12 : veto 128 (rows9.getD 12 0) 0 = true := by decide +kernel
theorem veto9_13 : veto 128 (rows9.getD 13 0) 0 = true := by decide +kernel
theorem veto9_14 : veto 128 (rows9.getD 14 0) 0 = true := by decide +kernel
theorem veto9_15 : veto 128 (rows9.getD 15 0) 315273964149670212 = true := by decide +kernel

theorem served9 : Served high9 kept9 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto9_0
  · exact veto9_1
  · exact veto9_2
  · exact veto9_3
  · exact veto9_4
  · exact veto9_5
  · exact veto9_6
  · exact veto9_7
  · exact veto9_8
  · exact veto9_9
  · exact veto9_10
  · exact veto9_11
  · exact veto9_12
  · exact veto9_13
  · exact veto9_14
  · exact veto9_15

end T17.Maps.Walk
