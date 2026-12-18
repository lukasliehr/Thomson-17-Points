import T17.MapWalkDash
import T17.MapWalkSlice17

/-! Original block 17, with 432 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active17 : List ℕ := [0x2080408082118200000800000000, 0x80000000000010a020821440200000, 0x0, 0x40000000000000000000000000000000, 0x6eef99c36cfef02204e0288214050081, 0x4000000000000000000000a08e7b9f0a, 0xfeec03dfc1cdc7cee0880a20a2022214, 0x32ff20fc0e214c5c3f70fe14acb72b73, 0x5908b7307bb000000000004a009da7cc, 0x70dc0f01937d3f386a803f0603c, 0x46181800000000012100200805000000, 0x12042090082121004000000008042048, 0x0, 0x6000101080220080101c4000000000, 0x9e73f0236e5b9f5c01b616e678424210, 0x880000034489647c39810]
theorem clip17_0 : secondTest 128 (rows17.getD 0 0) 841744912884572771172515586244608 659198274516043370444784645701632 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip17_1 : secondTest 128 (rows17.getD 1 0) 706152372780079677426619003688714240 664613997892458243138173978303004672 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip17_2 : secondTest 128 (rows17.getD 2 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip17_3 : secondTest 128 (rows17.getD 3 0) 85070591730234615865843651857942052864 85070591730234615865843651857942052864 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip17_4 : secondTest 128 (rows17.getD 4 0) 147459157217038282428992955212225642625 147459157177424201024142155687747977345 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip17_5 : secondTest 128 (rows17.getD 5 0) 85070591730234615865843652547527286570 85070591730234615865843652547527286538 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip17_6 : secondTest 128 (rows17.getD 6 0) 338932448312827183003156097913585873428 338849371563071282929537905931822703124 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip17_7 : secondTest 128 (rows17.getD 7 0) 67787402569383627574647957874900676467 67786104495149490429602969048843758451 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip17_8 : secondTest 128 (rows17.getD 8 0) 121005006584096391467402616127673575373 118346545521914487402120477678413653964 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip17_9 : secondTest 128 (rows17.getD 9 0) 160813653124613752436110440554557 143066544721418540815156595679292 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip17_10 : secondTest 128 (rows17.getD 10 0) 137035585468281658433091713750584524800 93171061607379434627266080761333153792 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip17_11 : secondTest 128 (rows17.getD 11 0) 23952725857518779250895713517003087948 23947533560041274403624492882150563912 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip17_12 : secondTest 128 (rows17.getD 12 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip17_13 : secondTest 128 (rows17.getD 13 0) 1163080843386495543259903897555173376 498461771176606912308847043890118656 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip17_14 : secondTest 128 (rows17.getD 14 0) 297019868349031634801381809128314389136 210620008058192893379663516804908728848 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip17_15 : secondTest 128 (rows17.getD 15 0) 10313648413303814221961232 10275869481440857060251664 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim17 : trimmed high17 kept17 active17 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip17_0
  · exact clip17_1
  · exact clip17_2
  · exact clip17_3
  · exact clip17_4
  · exact clip17_5
  · exact clip17_6
  · exact clip17_7
  · exact clip17_8
  · exact clip17_9
  · exact clip17_10
  · exact clip17_11
  · exact clip17_12
  · exact clip17_13
  · exact clip17_14
  · exact clip17_15

end T17.Maps.Walk
