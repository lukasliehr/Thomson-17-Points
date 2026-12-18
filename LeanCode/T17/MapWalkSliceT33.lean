import T17.MapWalkDash
import T17.MapWalkSlice33

/-! Original block 33, with 540 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active33 : List ℕ := [0x83001c0000000001900105c007008000, 0x5c00000c0060000000000, 0x4c63714e73600000000a40800000, 0xa000000007f9d8acc8400000e80db0, 0x4e7370098e060000050000018, 0x26e3667fc3fc5f2dec3f44ed3fbbfff0, 0x7c0104ffbf513dff3e1f3, 0x40ffc077e2eb2d01a4032b67f77ffe, 0x3f84082fc5f11883dba037201200404, 0x808153f6dddc1088f000000000000000, 0x38113d0499c00503c800000530fc14, 0x7d87d152db60f022a7f6eeec000000, 0x70109ef1333db00603000000, 0x600000600000000000, 0x523f0e2081220f95dd00000000000000, 0x8]
theorem clip33_0 : secondTest 128 (rows33.getD 0 0) 174129435355292881662896559115403822112 174129435355292881625993920832218365952 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip33_1 : secondTest 128 (rows33.getD 1 0) 6951323516877890817884160 6951323516833910352773120 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip33_2 : secondTest 128 (rows33.getD 2 0) 1549341784651384828399680120422400 1549341784613605896536722824495104 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip33_3 : secondTest 128 (rows33.getD 3 0) 915497263533155320715218066070945779 830767497375214767503407818444639664 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip33_4 : secondTest 128 (rows33.getD 4 0) 388547552318395223988844365208 388470181065939887721663168536 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip33_5 : secondTest 128 (rows33.getD 5 0) 158073768346167674904464070608299229168 51691394155125096517623139745933295600 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip33_6 : secondTest 128 (rows33.getD 6 0) 9369476013390918097036787 9369476013388169317966323 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip33_7 : secondTest 128 (rows33.getD 7 0) 43578942500183451704940430476539559934 337494262305406873255026305055293438 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip33_8 : secondTest 128 (rows33.getD 8 0) 5276682060562133118078110705666495588 5276682060252298653135625324154848260 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip33_9 : secondTest 128 (rows33.getD 9 0) 213682891766500353510248694837793521664 170812692754007535028187194490559135744 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip33_10 : secondTest 128 (rows33.getD 10 0) 291118319113601845418752717402209814 291118259382938272276825760490126356 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip33_11 : secondTest 128 (rows33.getD 11 0) 85723684364672112116264943974755598336 651791816942295247064170596109647872 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip33_12 : secondTest 128 (rows33.getD 12 0) 34682414500978167803711325697 34682414496366397741296779264 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip33_13 : secondTest 128 (rows33.getD 13 0) 7976995004254890457278129859018620928 1770887536629233221632 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip33_14 : secondTest 128 (rows33.getD 14 0) 111317938879128564452717307429027710992 109324096885451190643361588033873772544 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip33_15 : secondTest 128 (rows33.getD 15 0) 8 8 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim33 : trimmed high33 kept33 active33 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip33_0
  · exact clip33_1
  · exact clip33_2
  · exact clip33_3
  · exact clip33_4
  · exact clip33_5
  · exact clip33_6
  · exact clip33_7
  · exact clip33_8
  · exact clip33_9
  · exact clip33_10
  · exact clip33_11
  · exact clip33_12
  · exact clip33_13
  · exact clip33_14
  · exact clip33_15

end T17.Maps.Walk
