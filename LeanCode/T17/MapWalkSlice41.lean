import T17.MapWalkBlocks
/-! Original block 41, with 199 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept41 : List ℕ := [0x0, 0x0, 0x300000000, 0x20c0000000000008040000000000000, 0x60000f620000000, 0x4000000000e40000000, 0x9b800000900000000000000000000, 0xc90000d8000000000000000000000000, 0xc006dff00b7600000000000000000020, 0x500057be009bbe013200000006c00077, 0x9b8020, 0x5bb00002000000000000000000000000, 0x802000000000000000000000f601641, 0x8001f802b17807f78000000000000043, 0x410024020840300000000956f8248026, 0x2fb80002400000000000000000040380]
theorem veto41_0 : veto 128 (rows41.getD 0 0) 0 = true := by decide +kernel
theorem veto41_1 : veto 128 (rows41.getD 1 0) 0 = true := by decide +kernel
theorem veto41_2 : veto 128 (rows41.getD 2 0) 12884901888 = true := by decide +kernel
theorem veto41_3 : veto 128 (rows41.getD 3 0) 2720763553872249686591366511875588096 = true := by decide +kernel
theorem veto41_4 : veto 128 (rows41.getD 4 0) 432346621326393344 = true := by decide +kernel
theorem veto41_5 : veto 128 (rows41.getD 5 0) 18889465931539784138752 = true := by decide +kernel
theorem veto41_6 : veto 128 (rows41.getD 6 0) 50462635104765688391312423771963392 = true := by decide +kernel
theorem veto41_7 : veto 128 (rows41.getD 7 0) 267174844266051193534762139321842532352 = true := by decide +kernel
theorem veto41_8 : veto 128 (rows41.getD 8 0) 255247470967502662663997023237974261792 = true := by decide +kernel
theorem veto41_9 : veto 128 (rows41.getD 9 0) 106340019285967946011577227537029267575 = true := by decide +kernel
theorem veto41_10 : veto 128 (rows41.getD 10 0) 10190880 = true := by decide +kernel
theorem veto41_11 : veto 128 (rows41.getD 11 0) 121873592021985799125396485026541993984 = true := by decide +kernel
theorem veto41_12 : veto 128 (rows41.getD 12 0) 10644208559996396638487517475159152193 = true := by decide +kernel
theorem veto41_13 : veto 128 (rows41.getD 13 0) 170151406008289752660976019313501667395 = true := by decide +kernel
theorem veto41_14 : veto 128 (rows41.getD 14 0) 86400550053775066232028681035441274918 = true := by decide +kernel
theorem veto41_15 : veto 128 (rows41.getD 15 0) 63429098602124819967223302743226844032 = true := by decide +kernel

theorem served41 : Served high41 kept41 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto41_0
  · exact veto41_1
  · exact veto41_2
  · exact veto41_3
  · exact veto41_4
  · exact veto41_5
  · exact veto41_6
  · exact veto41_7
  · exact veto41_8
  · exact veto41_9
  · exact veto41_10
  · exact veto41_11
  · exact veto41_12
  · exact veto41_13
  · exact veto41_14
  · exact veto41_15

end T17.Maps.Walk
