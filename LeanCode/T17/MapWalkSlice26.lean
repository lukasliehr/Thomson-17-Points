import T17.MapWalkBlocks
/-! Original block 26, with 215 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept26 : List ℕ := [0x0, 0x0, 0x0, 0x0, 0x0, 0x20000000000000010000, 0xa0000000000000000000000000000000, 0x19, 0x0, 0x2000030000000000000000000, 0x7f1e2031d87f083013b00000016c0000, 0x600801a0002000000000000182430c50, 0x371f0371cf61fc38c4f981e0340103fe, 0xa00000369112000000000003c514c3, 0x8da2006a01ed12518e01a04036a10580, 0xb7c00500403720000000000020000076]
theorem veto26_0 : veto 128 (rows26.getD 0 0) 0 = true := by decide +kernel
theorem veto26_1 : veto 128 (rows26.getD 1 0) 0 = true := by decide +kernel
theorem veto26_2 : veto 128 (rows26.getD 2 0) 0 = true := by decide +kernel
theorem veto26_3 : veto 128 (rows26.getD 3 0) 0 = true := by decide +kernel
theorem veto26_4 : veto 128 (rows26.getD 4 0) 0 = true := by decide +kernel
theorem veto26_5 : veto 128 (rows26.getD 5 0) 151115727451828646903808 = true := by decide +kernel
theorem veto26_6 : veto 128 (rows26.getD 6 0) 212676479325586539664609129644855132160 = true := by decide +kernel
theorem veto26_7 : veto 128 (rows26.getD 7 0) 25 = true := by decide +kernel
theorem veto26_8 : veto 128 (rows26.getD 8 0) 0 = true := by decide +kernel
theorem veto26_9 : veto 128 (rows26.getD 9 0) 158456551702119852930058158080 = true := by decide +kernel
theorem veto26_10 : veto 128 (rows26.getD 10 0) 168968377356729975106341325068781223936 = true := by decide +kernel
theorem veto26_11 : veto 128 (rows26.getD 11 0) 127647458929174493979985828811901176912 = true := by decide +kernel
theorem veto26_12 : veto 128 (rows26.getD 12 0) 73268570834977981654161171648729908222 = true := by decide +kernel
theorem veto26_13 : veto 128 (rows26.getD 13 0) 830767514253142197358326007822881987 = true := by decide +kernel
theorem veto26_14 : veto 128 (rows26.getD 14 0) 188262307895537093603364130653755999616 = true := by decide +kernel
theorem veto26_15 : veto 128 (rows26.getD 15 0) 244245745657399992568799007894948282486 = true := by decide +kernel

theorem served26 : Served high26 kept26 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto26_0
  · exact veto26_1
  · exact veto26_2
  · exact veto26_3
  · exact veto26_4
  · exact veto26_5
  · exact veto26_6
  · exact veto26_7
  · exact veto26_8
  · exact veto26_9
  · exact veto26_10
  · exact veto26_11
  · exact veto26_12
  · exact veto26_13
  · exact veto26_14
  · exact veto26_15

end T17.Maps.Walk
