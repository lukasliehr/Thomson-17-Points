import T17.MapWalkBlocks
/-! Original block 31, with 262 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept31 : List ℕ := [0x800210000000000060000, 0x20005c393008c7f1e0e1f803e800000, 0x880000000000273b716f9bc71c, 0x1001700203a208097000f9f480, 0x1004010008040000000000000, 0x7000000000000f7c3c3f17dfa000100, 0xc1c0800d3c83001a0200000770008, 0xee1000060800000000036920e8060e42, 0x1e978, 0x10000800000000000000000000, 0x200000, 0x0, 0x200000000220000880000000000000, 0x140000, 0x0, 0xf2ff2ee8c4004c4c06603c0000000000]
theorem veto31_0 : veto 128 (rows31.getD 0 0) 9672015299471465813245952 = true := by decide +kernel
theorem veto31_1 : veto 128 (rows31.getD 1 0) 2658572898604500205653091918349860864 = true := by decide +kernel
theorem veto31_2 : veto 128 (rows31.getD 2 0) 10775030101939960955604458784540 = true := by decide +kernel
theorem veto31_3 : veto 128 (rows31.getD 3 0) 1268095494441596375404029539456 = true := by decide +kernel
theorem veto31_4 : veto 128 (rows31.getD 4 0) 79305609333824786210412822528 = true := by decide +kernel
theorem veto31_5 : veto 128 (rows31.getD 5 0) 9304595970494415680778819609443696896 = true := by decide +kernel
theorem veto31_6 : veto 128 (rows31.getD 6 0) 62876103852648999225042224993992712 = true := by decide +kernel
theorem veto31_7 : veto 128 (rows31.getD 7 0) 316439340224391390157320314414034193986 = true := by decide +kernel
theorem veto31_8 : veto 128 (rows31.getD 8 0) 125304 = true := by decide +kernel
theorem veto31_9 : veto 128 (rows31.getD 9 0) 1267660271634786318530100854784 = true := by decide +kernel
theorem veto31_10 : veto 128 (rows31.getD 10 0) 2097152 = true := by decide +kernel
theorem veto31_11 : veto 128 (rows31.getD 11 0) 0 = true := by decide +kernel
theorem veto31_12 : veto 128 (rows31.getD 12 0) 166153499475683452092146518853681152 = true := by decide +kernel
theorem veto31_13 : veto 128 (rows31.getD 13 0) 1310720 = true := by decide +kernel
theorem veto31_14 : veto 128 (rows31.getD 14 0) 0 = true := by decide +kernel
theorem veto31_15 : veto 128 (rows31.getD 15 0) 322998162111310915801410722725258854400 = true := by decide +kernel

theorem served31 : Served high31 kept31 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto31_0
  · exact veto31_1
  · exact veto31_2
  · exact veto31_3
  · exact veto31_4
  · exact veto31_5
  · exact veto31_6
  · exact veto31_7
  · exact veto31_8
  · exact veto31_9
  · exact veto31_10
  · exact veto31_11
  · exact veto31_12
  · exact veto31_13
  · exact veto31_14
  · exact veto31_15

end T17.Maps.Walk
