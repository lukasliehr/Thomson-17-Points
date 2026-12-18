import T17.MapWalkDash
import T17.MapWalkSlice16

/-! Original block 16, with 302 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active16 : List ℕ := [0x5f81bf0001000000007e000600480, 0x90000000000000000000000000001e00, 0x4046400000140604036200000006c40e, 0x1910000020, 0x4784b100ac71b0170bbb167615120000, 0x41766017660000000000000000000000, 0x212a31c0e0089e9409000003, 0xc03587c5d6cddf07e039b00000140139, 0x1c1781f000000602f000000000000003, 0x901601000000088000000000060040, 0xa4b87001600007100c40000000000000, 0x30b4c11018180000440000000, 0x40005000000009000000000b9c110632, 0x8000086000000, 0x82014000440210000, 0x8000000000000000000000000]
theorem clip16_0 : secondTest 128 (rows16.getD 0 0) 72532110218512035971316745630649728 30993735311245552531457492582925440 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip16_1 : secondTest 128 (rows16.getD 1 0) 191408831393027885698148216680369700352 191408831393027885698148216680369626624 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip16_2 : secondTest 128 (rows16.getD 2 0) 85601504084053682093544159843645318158 85435350584570894431369842651105248270 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip16_3 : secondTest 128 (rows16.getD 3 0) 247229055027 107642617888 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip16_4 : secondTest 128 (rows16.getD 4 0) 148274859697008453277831938556493955072 95064160925924332437310563180598132736 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip16_5 : secondTest 128 (rows16.getD 5 0) 257155643220547113777951754644757676032 87014459720463800789131718082632351744 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip16_6 : secondTest 128 (rows16.getD 6 0) 30071660254240583207975124995 10264015162404051681057701891 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip16_7 : secondTest 128 (rows16.getD 7 0) 255823974834236242030110057902162838521 255489720723929376875223681473340244281 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip16_8 : secondTest 128 (rows16.getD 8 0) 125443335250941105804881828128988594179 37340442155321848354074718683778777091 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip16_9 : secondTest 128 (rows16.getD 9 0) 6070890376781014061369766273731133516 748137039868458186319380531011518528 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip16_10 : secondTest 128 (rows16.getD 10 0) 232243337194671865411935465179986264064 218951045669510977236670906287653912576 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip16_11 : secondTest 128 (rows16.getD 11 0) 242418721361277003104029507648 241180781321126931657725575168 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip16_12 : secondTest 128 (rows16.getD 12 0) 85072214323002950500775913514714859446 85072214323002950500775913514714859058 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip16_13 : secondTest 128 (rows16.getD 13 0) 2251803135574016 2251802061832192 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip16_14 : secondTest 128 (rows16.getD 14 0) 155650067861164589056 149885425116680093696 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip16_15 : secondTest 128 (rows16.getD 15 0) 638777136124267852941624344576 633825300114114700748351602688 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim16 : trimmed high16 kept16 active16 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip16_0
  · exact clip16_1
  · exact clip16_2
  · exact clip16_3
  · exact clip16_4
  · exact clip16_5
  · exact clip16_6
  · exact clip16_7
  · exact clip16_8
  · exact clip16_9
  · exact clip16_10
  · exact clip16_11
  · exact clip16_12
  · exact clip16_13
  · exact clip16_14
  · exact clip16_15

end T17.Maps.Walk
