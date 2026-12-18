import T17.MapWalkDash
import T17.MapWalkSlice19

/-! Original block 19, with 243 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active19 : List ℕ := [0x0, 0x84200200000000000000000000000000, 0x40000000000000000000000000000000, 0x42000084200200000000000000000000, 0x1000000000000, 0x0, 0x4c1e0648000000000000000000000000, 0x2108000005fa1c081a06, 0x1c000008000000000000000000000000, 0x89898c007dc00d942cffe800f3380ff7, 0x3fb7636e0219fd80f841bd0dfc05db01, 0x1ff85040a7c23f100b02d9f700f90, 0x1000001800000000000000000, 0x7, 0x1c00180000000000000000060002, 0xc01c000000001801c00000000000000]
theorem clip19_0 : secondTest 128 (rows19.getD 0 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip19_1 : secondTest 128 (rows19.getD 1 0) 186258113474180543993986812216285855744 175624289507901217010756355734043099136 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip19_2 : secondTest 128 (rows19.getD 2 0) 85070591730234615865843651857942052864 85070591730234615865843651857942052864 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip19_3 : secondTest 128 (rows19.getD 3 0) 263187803324176390479902983199630819328 87729058189827837660466099783846592512 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip19_4 : secondTest 128 (rows19.getD 4 0) 1901475900342355642719099944968 281474976710656 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip19_5 : secondTest 128 (rows19.getD 5 0) 8388608 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip19_6 : secondTest 128 (rows19.getD 6 0) 271318742104522666090851652810085236736 101177223984294974106600101889854930944 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip19_7 : secondTest 128 (rows19.getD 7 0) 165430436888396048178694 155985667893859738720774 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip19_8 : secondTest 128 (rows19.getD 8 0) 37218384515802944555421298436201250816 37218384515802944555421298436201250816 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip19_9 : secondTest 128 (rows19.getD 9 0) 183152356866652155171886734216976142327 182818419668415061315948705824741265399 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip19_10 : secondTest 128 (rows19.getD 10 0) 84696663801363844342523349742683282177 84693570733860601836335282078152514305 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip19_11 : secondTest 128 (rows19.getD 11 0) 10383099536135441319518531308490640 10374849903695934671055842375110544 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip19_12 : secondTest 128 (rows19.getD 12 0) 171553493357060122091029357849036718080 79228169597814061898011770880 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip19_13 : secondTest 128 (rows19.getD 13 0) 6597070290951 7 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip19_14 : secondTest 128 (rows19.getD 14 0) 1329795910681458355387959232711491590 567914896542482484152172431147010 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip19_15 : secondTest 128 (rows19.getD 15 0) 15959822468921433508762950029470072832 15959822468921433508762950029470072832 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim19 : trimmed high19 kept19 active19 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip19_0
  · exact clip19_1
  · exact clip19_2
  · exact clip19_3
  · exact clip19_4
  · exact clip19_5
  · exact clip19_6
  · exact clip19_7
  · exact clip19_8
  · exact clip19_9
  · exact clip19_10
  · exact clip19_11
  · exact clip19_12
  · exact clip19_13
  · exact clip19_14
  · exact clip19_15

end T17.Maps.Walk
