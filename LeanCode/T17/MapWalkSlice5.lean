import T17.MapWalkBlocks
/-! Original block 5, with 48 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept5 : List ℕ := [0x0, 0x22200c9000000000000000000000, 0x0, 0x18080040c00a001401080000008880, 0xa00d100a0000000000000000000000, 0x78010000000000000000008f, 0x0, 0x0, 0x0, 0x48000000000000000000000000000000, 0x980000080, 0x18000, 0x0, 0x0, 0x0, 0x0]
theorem veto5_0 : veto 128 (rows5.getD 0 0) 0 = true := by decide +kernel
theorem veto5_1 : veto 128 (rows5.getD 1 0) 692141115630049133864625805197312 = true := by decide +kernel
theorem veto5_2 : veto 128 (rows5.getD 2 0) 0 = true := by decide +kernel
theorem veto5_3 : veto 128 (rows5.getD 3 0) 124777403920866687486487538121607296 = true := by decide +kernel
theorem veto5_4 : veto 128 (rows5.getD 4 0) 831032439435870218723242910892949504 = true := by decide +kernel
theorem veto5_5 : veto 128 (rows5.getD 5 0) 37139410104381022876148433039 = true := by decide +kernel
theorem veto5_6 : veto 128 (rows5.getD 6 0) 0 = true := by decide +kernel
theorem veto5_7 : veto 128 (rows5.getD 7 0) 0 = true := by decide +kernel
theorem veto5_8 : veto 128 (rows5.getD 8 0) 0 = true := by decide +kernel
theorem veto5_9 : veto 128 (rows5.getD 9 0) 95704415696513942849074108340184809472 = true := by decide +kernel
theorem veto5_10 : veto 128 (rows5.getD 10 0) 40802189440 = true := by decide +kernel
theorem veto5_11 : veto 128 (rows5.getD 11 0) 98304 = true := by decide +kernel
theorem veto5_12 : veto 128 (rows5.getD 12 0) 0 = true := by decide +kernel
theorem veto5_13 : veto 128 (rows5.getD 13 0) 0 = true := by decide +kernel
theorem veto5_14 : veto 128 (rows5.getD 14 0) 0 = true := by decide +kernel
theorem veto5_15 : veto 128 (rows5.getD 15 0) 0 = true := by decide +kernel

theorem served5 : Served high5 kept5 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto5_0
  · exact veto5_1
  · exact veto5_2
  · exact veto5_3
  · exact veto5_4
  · exact veto5_5
  · exact veto5_6
  · exact veto5_7
  · exact veto5_8
  · exact veto5_9
  · exact veto5_10
  · exact veto5_11
  · exact veto5_12
  · exact veto5_13
  · exact veto5_14
  · exact veto5_15

end T17.Maps.Walk
