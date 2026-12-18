import T17.MapWalkBlocks
/-! Original block 16, with 406 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept16 : List ℕ := [0xdf81bf020500041a0f7e000600d80, 0x90000000000000000000000000013e00, 0x40664000001c06640bf2000c0016e40e, 0x3990000033, 0x6f8cb300ac71b0170bbb1776171a0000, 0xc1766017e60000000002010000400000, 0x612ab1c0e509de940b000003, 0xc075e7c5d6eddf07e139b000001c03f9, 0x5e5f81f000004603f000000000000003, 0x49136014000000c80000000003e004c, 0xaeb87093600007902e40000000000000, 0x30f4c11018d80000e40000040, 0x40005000000009000000000b9c1107b6, 0x80000c6000000, 0x87014200ce2290000, 0x8100010100000000000000000]
theorem veto16_0 : veto 128 (rows16.getD 0 0) 72532110218512035971316745630649728 = true := by decide +kernel
theorem veto16_1 : veto 128 (rows16.getD 1 0) 191408831393027885698148216680369700352 = true := by decide +kernel
theorem veto16_2 : veto 128 (rows16.getD 2 0) 85601504084053682093544159843645318158 = true := by decide +kernel
theorem veto16_3 : veto 128 (rows16.getD 3 0) 247229055027 = true := by decide +kernel
theorem veto16_4 : veto 128 (rows16.getD 4 0) 148274859697008453277831938556493955072 = true := by decide +kernel
theorem veto16_5 : veto 128 (rows16.getD 5 0) 257155643220547113777951754644757676032 = true := by decide +kernel
theorem veto16_6 : veto 128 (rows16.getD 6 0) 30071660254240583207975124995 = true := by decide +kernel
theorem veto16_7 : veto 128 (rows16.getD 7 0) 255823974834236242030110057902162838521 = true := by decide +kernel
theorem veto16_8 : veto 128 (rows16.getD 8 0) 125443335250941105804881828128988594179 = true := by decide +kernel
theorem veto16_9 : veto 128 (rows16.getD 9 0) 6070890376781014061369766273731133516 = true := by decide +kernel
theorem veto16_10 : veto 128 (rows16.getD 10 0) 232243337194671865411935465179986264064 = true := by decide +kernel
theorem veto16_11 : veto 128 (rows16.getD 11 0) 242418721361277003104029507648 = true := by decide +kernel
theorem veto16_12 : veto 128 (rows16.getD 12 0) 85072214323002950500775913514714859446 = true := by decide +kernel
theorem veto16_13 : veto 128 (rows16.getD 13 0) 2251803135574016 = true := by decide +kernel
theorem veto16_14 : veto 128 (rows16.getD 14 0) 155650067861164589056 = true := by decide +kernel
theorem veto16_15 : veto 128 (rows16.getD 15 0) 638777136124267852941624344576 = true := by decide +kernel

theorem served16 : Served high16 kept16 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto16_0
  · exact veto16_1
  · exact veto16_2
  · exact veto16_3
  · exact veto16_4
  · exact veto16_5
  · exact veto16_6
  · exact veto16_7
  · exact veto16_8
  · exact veto16_9
  · exact veto16_10
  · exact veto16_11
  · exact veto16_12
  · exact veto16_13
  · exact veto16_14
  · exact veto16_15

end T17.Maps.Walk
