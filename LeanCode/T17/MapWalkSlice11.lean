import T17.MapWalkBlocks
/-! Original block 11, with 58 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept11 : List ℕ := [0x0, 0x400000000000, 0x0, 0x0, 0x0, 0x600000000000000000000000000, 0x400400000000000000000000000000, 0x201805002000000, 0x1400000000000000000000000000, 0x20180140022801400000000050000000, 0x400002d, 0x21000000010800000000000000, 0xb50b41, 0x480000000000000000000000000000, 0x30006d40480000000400, 0x40000000000000000000]
theorem veto11_0 : veto 128 (rows11.getD 0 0) 0 = true := by decide +kernel
theorem veto11_1 : veto 128 (rows11.getD 1 0) 70368744177664 = true := by decide +kernel
theorem veto11_2 : veto 128 (rows11.getD 2 0) 0 = true := by decide +kernel
theorem veto11_3 : veto 128 (rows11.getD 3 0) 0 = true := by decide +kernel
theorem veto11_4 : veto 128 (rows11.getD 4 0) 0 = true := by decide +kernel
theorem veto11_5 : veto 128 (rows11.getD 5 0) 121694457621910022543683507716096 = true := by decide +kernel
theorem veto11_6 : veto 128 (rows11.getD 6 0) 332388128584643574907647554075230208 = true := by decide +kernel
theorem veto11_7 : veto 128 (rows11.getD 7 0) 144537744171859968 = true := by decide +kernel
theorem veto11_8 : veto 128 (rows11.getD 8 0) 405648192073033408478945025720320 = true := by decide +kernel
theorem veto11_9 : veto 128 (rows11.getD 9 0) 42659936343401481315979966667772919808 = true := by decide +kernel
theorem veto11_10 : veto 128 (rows11.getD 10 0) 67108909 = true := by decide +kernel
theorem veto11_11 : veto 128 (rows11.getD 11 0) 2614529362989746345412963336192 = true := by decide +kernel
theorem veto11_12 : veto 128 (rows11.getD 12 0) 11864897 = true := by decide +kernel
theorem veto11_13 : veto 128 (rows11.getD 13 0) 373845373814507589254195735703846912 = true := by decide +kernel
theorem veto11_14 : veto 128 (rows11.getD 14 0) 226681463549056451085312 = true := by decide +kernel
theorem veto11_15 : veto 128 (rows11.getD 15 0) 302231454903657293676544 = true := by decide +kernel

theorem served11 : Served high11 kept11 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto11_0
  · exact veto11_1
  · exact veto11_2
  · exact veto11_3
  · exact veto11_4
  · exact veto11_5
  · exact veto11_6
  · exact veto11_7
  · exact veto11_8
  · exact veto11_9
  · exact veto11_10
  · exact veto11_11
  · exact veto11_12
  · exact veto11_13
  · exact veto11_14
  · exact veto11_15

end T17.Maps.Walk
