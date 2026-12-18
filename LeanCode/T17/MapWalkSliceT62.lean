import T17.MapWalkDash
import T17.MapWalkSlice62

/-! Original block 62, with 377 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active62 : List ℕ := [0x40c280c0c00000013583000b00000200, 0x26e6bed10081810000210baa72188e8, 0x200201000000000000e2, 0x70280069000004001000206000002800, 0x31000440020c4019c801b50c001833, 0x1980000000008024000000, 0x159a16f27fb02030030300d00000000, 0x8109f141b810a104036000000000, 0x280010467cf1df50802000000077f9d4, 0x519b425000088194c80008000080b22c, 0xfd00efc6ee940f4d03178e20d7a7f828, 0x3818347f43e60, 0x20000000000000000000000000, 0x10000000000000000000000000000, 0x2201208840400400000000400200, 0x9f5e00e00060c0100000022006000000]
theorem clip62_0 : secondTest 128 (rows62.getD 0 0) 257592458574046279054826653482664067584 86080508740447964486346574376485257728 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip62_1 : secondTest 128 (rows62.getD 1 0) 15197447024057538177058856203358144744 3231797645872314589971854270218209512 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip62_2 : secondTest 128 (rows62.getD 2 0) 227620502276093734027490 151152692997570103869666 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip62_3 : secondTest 128 (rows62.getD 3 0) 149081235721366252004904175698689665025 149081235721209053758741946506558842880 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip62_4 : secondTest 128 (rows62.getD 4 0) 257034411387907103284334229433882675 254422882790372941907810227589224499 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip62_5 : secondTest 128 (rows62.getD 5 0) 30827608400173594583236608 30827608400173594314801152 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip62_6 : secondTest 128 (rows62.getD 6 0) 1794616690844944534405482651737653250 1794616690840107797965240819228082176 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip62_7 : secondTest 128 (rows62.getD 7 0) 2661075746047672830767782164414070784 2617218557670461265995441276715008 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip62_8 : secondTest 128 (rows62.getD 8 0) 223726018451316400691606855116473760214 53169449934590216254454196332052085204 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip62_9 : secondTest 128 (rows62.getD 9 0) 127085487868009549419816165142985486893 108473618648948209475388444546168828460 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip62_10 : secondTest 128 (rows62.getD 10 0) 336309930789163671433193763692660389928 336299546190491592033135784338641123368 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip62_11 : secondTest 128 (rows62.getD 11 0) 986843092647922 986825778019936 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip62_12 : secondTest 128 (rows62.getD 12 0) 2535301200456458803010586279936 2535301200456458802993406410752 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip62_13 : secondTest 128 (rows62.getD 13 0) 5192296858534827628530565048697344 5192296858534827628530496329220096 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip62_14 : secondTest 128 (rows62.getD 14 0) 689692501519201480543368445428224 689691222924309144138317901595136 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip62_15 : secondTest 128 (rows62.getD 15 0) 296905936711963880518038089958554599680 211835344981729264652194433081934872576 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim62 : trimmed high62 kept62 active62 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip62_0
  · exact clip62_1
  · exact clip62_2
  · exact clip62_3
  · exact clip62_4
  · exact clip62_5
  · exact clip62_6
  · exact clip62_7
  · exact clip62_8
  · exact clip62_9
  · exact clip62_10
  · exact clip62_11
  · exact clip62_12
  · exact clip62_13
  · exact clip62_14
  · exact clip62_15

end T17.Maps.Walk
