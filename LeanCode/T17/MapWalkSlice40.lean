import T17.MapWalkBlocks
/-! Original block 40, with 95 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept40 : List ℕ := [0xc8008e4005cb40000000000000000610, 0x102724000000000003418848c5d6, 0x8000000000000019b818608800280000, 0x654, 0x0, 0x0, 0x0, 0x0, 0x40001800000000000000000000000000, 0x800000000, 0x8450000000000000000000000000000, 0x0, 0x100000004000000, 0x800000000000, 0x42200010000183000200011200008000, 0x123c10]
theorem veto40_0 : veto 128 (rows40.getD 0 0) 265848484331542433252822617275947288080 = true := by decide +kernel
theorem veto40_1 : veto 128 (rows40.getD 1 0) 327619593456836604375358320985558 = true := by decide +kernel
theorem veto40_2 : veto 128 (rows40.getD 2 0) 170141183460469232206121364398277132288 = true := by decide +kernel
theorem veto40_3 : veto 128 (rows40.getD 3 0) 1620 = true := by decide +kernel
theorem veto40_4 : veto 128 (rows40.getD 4 0) 0 = true := by decide +kernel
theorem veto40_5 : veto 128 (rows40.getD 5 0) 0 = true := by decide +kernel
theorem veto40_6 : veto 128 (rows40.getD 6 0) 0 = true := by decide +kernel
theorem veto40_7 : veto 128 (rows40.getD 7 0) 0 = true := by decide +kernel
theorem veto40_8 : veto 128 (rows40.getD 8 0) 85071078508065103505933826591972917248 = true := by decide +kernel
theorem veto40_9 : veto 128 (rows40.getD 9 0) 34359738368 = true := by decide +kernel
theorem veto40_10 : veto 128 (rows40.getD 10 0) 10992092449518230089599060728958943232 = true := by decide +kernel
theorem veto40_11 : veto 128 (rows40.getD 11 0) 0 = true := by decide +kernel
theorem veto40_12 : veto 128 (rows40.getD 12 0) 72057594105036800 = true := by decide +kernel
theorem veto40_13 : veto 128 (rows40.getD 13 0) 140737488355328 = true := by decide +kernel
theorem veto40_14 : veto 128 (rows40.getD 14 0) 87895202488929989879966630275335618560 = true := by decide +kernel
theorem veto40_15 : veto 128 (rows40.getD 15 0) 1195024 = true := by decide +kernel

theorem served40 : Served high40 kept40 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto40_0
  · exact veto40_1
  · exact veto40_2
  · exact veto40_3
  · exact veto40_4
  · exact veto40_5
  · exact veto40_6
  · exact veto40_7
  · exact veto40_8
  · exact veto40_9
  · exact veto40_10
  · exact veto40_11
  · exact veto40_12
  · exact veto40_13
  · exact veto40_14
  · exact veto40_15

end T17.Maps.Walk
