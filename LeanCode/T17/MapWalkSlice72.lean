import T17.MapWalkBlocks
/-! Original block 72, with 117 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept72 : List ℕ := [0x2000000004008000c000000010000, 0x14002000000080280000000000000, 0x18000000000010000130, 0x1000100000000000000040000400020, 0x800000000000000080004000000000, 0x100000000008000000000000580000, 0x2000000000000044, 0x2000010424000000008100300000, 0x8000000000000000000000000000000, 0x10000000010000400800800000, 0x1020000006800, 0x0, 0x80000000000000000000000000000, 0xa20000400000377000024000, 0x810b1010315000901049818d00e00000, 0x10008581004084025060005305020000]
theorem veto72_0 : veto 128 (rows72.getD 0 0) 10384593717372034289294939349123072 = true := by decide +kernel
theorem veto72_1 : veto 128 (rows72.getD 1 0) 6490529529493710818434882270658560 = true := by decide +kernel
theorem veto72_2 : veto 128 (rows72.getD 2 0) 113336795588871753564464 = true := by decide +kernel
theorem veto72_3 : veto 128 (rows72.getD 3 0) 1329248278194519524574235405582336032 = true := by decide +kernel
theorem veto72_4 : veto 128 (rows72.getD 4 0) 664613997892457936487932602037043200 = true := by decide +kernel
theorem veto72_5 : veto 128 (rows72.getD 5 0) 83076749736595020988350898434998272 = true := by decide +kernel
theorem veto72_6 : veto 128 (rows72.getD 6 0) 2305843009213694020 = true := by decide +kernel
theorem veto72_7 : veto 128 (rows72.getD 7 0) 649037421807571746753758746378240 = true := by decide +kernel
theorem veto72_8 : veto 128 (rows72.getD 8 0) 10633823966279326983230456482242756608 = true := by decide +kernel
theorem veto72_9 : veto 128 (rows72.getD 9 0) 1267650600246676215973525061632 = true := by decide +kernel
theorem veto72_10 : veto 128 (rows72.getD 10 0) 283673999992832 = true := by decide +kernel
theorem veto72_11 : veto 128 (rows72.getD 11 0) 0 = true := by decide +kernel
theorem veto72_12 : veto 128 (rows72.getD 12 0) 41538374868278621028243970633760768 = true := by decide +kernel
theorem veto72_13 : veto 128 (rows72.getD 13 0) 50136572771649582805001846784 = true := by decide +kernel
theorem veto72_14 : veto 128 (rows72.getD 14 0) 171527852523163771567780967824687628288 = true := by decide +kernel
theorem veto72_15 : veto 128 (rows72.getD 15 0) 21270355713546898626243040201209413632 = true := by decide +kernel

theorem served72 : Served high72 kept72 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto72_0
  · exact veto72_1
  · exact veto72_2
  · exact veto72_3
  · exact veto72_4
  · exact veto72_5
  · exact veto72_6
  · exact veto72_7
  · exact veto72_8
  · exact veto72_9
  · exact veto72_10
  · exact veto72_11
  · exact veto72_12
  · exact veto72_13
  · exact veto72_14
  · exact veto72_15

end T17.Maps.Walk
