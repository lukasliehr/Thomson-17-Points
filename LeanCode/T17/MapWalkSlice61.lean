import T17.MapWalkBlocks
/-! Original block 61, with 329 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept61 : List ℕ := [0x1505c803c410307030400004000d7e36, 0x440e2300500000002880091e28ce7480, 0xea0300000000716008b078980006d21, 0x400410100680623840606c2c0120cc88, 0x8684010e2c1100183a43214e98281011, 0x100028e2c43de9fd31e, 0x10000200000000000000028040400000, 0x260504000000000800002000100, 0x50000000000000000000000000000000, 0x800001600020000, 0x800806000000000, 0x0, 0x56c00080030400000028000000000000, 0x40000180f020b58a0018e0bac0120, 0x1d06400040000019a81000008000000, 0xfe5a3efb6770400c68280fb0]
theorem veto61_0 : veto 128 (rows61.getD 0 0) 27943806176059758827201163443225591350 = true := by decide +kernel
theorem veto61_1 : veto 128 (rows61.getD 1 0) 90460905778488695541349093283124376704 = true := by decide +kernel
theorem veto61_2 : veto 128 (rows61.getD 2 0) 19440932994015403383831410742690606369 = true := by decide +kernel
theorem veto61_3 : veto 128 (rows61.getD 3 0) 85091686705885130224724517348104522888 = true := by decide +kernel
theorem veto61_4 : veto 128 (rows61.getD 4 0) 178801956025747095685440047237862789137 = true := by decide +kernel
theorem veto61_5 : veto 128 (rows61.getD 5 0) 4722550616174423429918 = true := by decide +kernel
theorem veto61_6 : veto 128 (rows61.getD 6 0) 21267688497377861269801763608845090816 = true := by decide +kernel
theorem veto61_7 : veto 128 (rows61.getD 7 0) 48195558980710880339377407394048 = true := by decide +kernel
theorem veto61_8 : veto 128 (rows61.getD 8 0) 106338239662793269832304564822427566080 = true := by decide +kernel
theorem veto61_9 : veto 128 (rows61.getD 9 0) 576460846792835072 = true := by decide +kernel
theorem veto61_10 : veto 128 (rows61.getD 10 0) 576601902108639232 = true := by decide +kernel
theorem veto61_11 : veto 128 (rows61.getD 11 0) 0 = true := by decide +kernel
theorem veto61_12 : veto 128 (rows61.getD 12 0) 115310538776479544532994227174887129088 = true := by decide +kernel
theorem veto61_13 : veto 128 (rows61.getD 13 0) 20769194879923087553879603631882528 = true := by decide +kernel
theorem veto61_14 : veto 128 (rows61.getD 14 0) 2411253984558465255545849124466196480 = true := by decide +kernel
theorem veto61_15 : veto 128 (rows61.getD 15 0) 78718293242695192306248060848 = true := by decide +kernel

theorem served61 : Served high61 kept61 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto61_0
  · exact veto61_1
  · exact veto61_2
  · exact veto61_3
  · exact veto61_4
  · exact veto61_5
  · exact veto61_6
  · exact veto61_7
  · exact veto61_8
  · exact veto61_9
  · exact veto61_10
  · exact veto61_11
  · exact veto61_12
  · exact veto61_13
  · exact veto61_14
  · exact veto61_15

end T17.Maps.Walk
