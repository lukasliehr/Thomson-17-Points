import T17.MapWalkBlocks
/-! Original block 7, with 293 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept7 : List ℕ := [0x61900e000680000080010c000e04020, 0x440000060018003000800000000000c0, 0x800007c80c0000009200000000000000, 0x5, 0x10002800000000000000000000, 0xb3016600400000000000, 0xb20166000000000, 0x20001fb020000043805c80000000140, 0x0, 0x0, 0x40c02005a0000104400000000000, 0x4100300c204000000000000000000000, 0xe1bccd01fc87f7360300000000032318, 0x35fc7800b2bf2c41bb1b2eecd82a9ff2, 0x4886310000000000000000000040d98, 0x1fc1e761bf0b22d8341042c88ff98234]
theorem veto7_0 : veto 128 (rows7.getD 0 0) 8105193143406997409164126327064772640 = true := by decide +kernel
theorem veto7_1 : veto 128 (rows7.getD 1 0) 90387504188772269548195401095597523136 = true := by decide +kernel
theorem veto7_2 : veto 128 (rows7.getD 2 0) 170141341286682780274624339609668026368 = true := by decide +kernel
theorem veto7_3 : veto 128 (rows7.getD 3 0) 5 = true := by decide +kernel
theorem veto7_4 : veto 128 (rows7.getD 4 0) 1267698957261013986663691452416 = true := by decide +kernel
theorem veto7_5 : veto 128 (rows7.getD 5 0) 845329397122700815630336 = true := by decide +kernel
theorem veto7_6 : veto 128 (rows7.getD 6 0) 801665335244619776 = true := by decide +kernel
theorem veto7_7 : veto 128 (rows7.getD 7 0) 2658496160867196575293293022964351296 = true := by decide +kernel
theorem veto7_8 : veto 128 (rows7.getD 8 0) 0 = true := by decide +kernel
theorem veto7_9 : veto 128 (rows7.getD 9 0) 0 = true := by decide +kernel
theorem veto7_10 : veto 128 (rows7.getD 10 0) 1313295932156967751578935510433792 = true := by decide +kernel
theorem veto7_11 : veto 128 (rows7.getD 11 0) 86400794242399348756838237975185719296 = true := by decide +kernel
theorem veto7_12 : veto 128 (rows7.getD 12 0) 300056608912362124985710122475056210712 = true := by decide +kernel
theorem veto7_13 : veto 128 (rows7.getD 13 0) 71759976529423201603134181905103757298 = true := by decide +kernel
theorem veto7_14 : veto 128 (rows7.getD 14 0) 6025073582101761792696748016476097944 = true := by decide +kernel
theorem veto7_15 : veto 128 (rows7.getD 15 0) 42212874143904920820434461504371786292 = true := by decide +kernel

theorem served7 : Served high7 kept7 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto7_0
  · exact veto7_1
  · exact veto7_2
  · exact veto7_3
  · exact veto7_4
  · exact veto7_5
  · exact veto7_6
  · exact veto7_7
  · exact veto7_8
  · exact veto7_9
  · exact veto7_10
  · exact veto7_11
  · exact veto7_12
  · exact veto7_13
  · exact veto7_14
  · exact veto7_15

end T17.Maps.Walk
