import T17.MapWalkDash
import T17.MapWalkSlice68

/-! Original block 68, with 159 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active68 : List ℕ := [0x1818006002a87c7e053d200d00000027, 0x8d94200006c4000000c000004, 0x4000000011c105f9c20000210, 0x2584040819210, 0x200000000000000000000000000000, 0x10900400018380000000000000000000, 0x400000000000000000000000000001, 0x1000000000200, 0x28d80070000000000000008000000200, 0x400400000000000c04000000000001c0, 0x2012000402000000000000000, 0xc0008c000000200000010000008000, 0x800000000000000000000000, 0x0, 0x20fe1bfc870e4300002, 0x0]
theorem clip68_0 : secondTest 128 (rows68.getD 0 0) 32026094630169085082515483241845096695 32026094630169075637601580485034639399 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip68_1 : secondTest 128 (rows68.getD 1 0) 332308018354265934905178488116872196 701063336357241380741966725124 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip68_2 : secondTest 128 (rows68.getD 2 0) 664614314805108013978254665272918548 316912650077526315804731114000 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip68_3 : secondTest 128 (rows68.getD 3 0) 2212665154449936 659982936805904 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip68_4 : secondTest 128 (rows68.getD 4 0) 498460498419343452338927647605129216 166153499473114484112975882535043072 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip68_5 : secondTest 128 (rows68.getD 5 0) 202790427237101432188191326917500076033 22015419810294542506751669030096994304 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip68_6 : secondTest 128 (rows68.getD 6 0) 2326148992623602777581662355494797313 332306998946228968225951765070086145 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip68_7 : secondTest 128 (rows68.getD 7 0) 5316911985693594843415139761988305408 281474976711168 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip68_8 : secondTest 128 (rows68.getD 8 0) 75579081946387152563107401613266911744 54290664826394359281520680645003575808 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip68_9 : secondTest 128 (rows68.getD 9 0) 85091360917670115439698114749822697920 85091360917668755398006933103925264832 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip68_10 : secondTest 128 (rows68.getD 10 0) 475717168155181675403607539712 158804496847475152116028276736 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip68_11 : secondTest 128 (rows68.getD 11 0) 1007337123364437827437092175601500160 996932088781439491980929849580617728 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip68_12 : secondTest 128 (rows68.getD 12 0) 324558170157572391669358561067008 39614081257132168796771975168 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip68_13 : secondTest 128 (rows68.getD 13 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip68_14 : secondTest 128 (rows68.getD 14 0) 17117551619149401161730 9737701067611209465858 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip68_15 : secondTest 128 (rows68.getD 15 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim68 : trimmed high68 kept68 active68 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip68_0
  · exact clip68_1
  · exact clip68_2
  · exact clip68_3
  · exact clip68_4
  · exact clip68_5
  · exact clip68_6
  · exact clip68_7
  · exact clip68_8
  · exact clip68_9
  · exact clip68_10
  · exact clip68_11
  · exact clip68_12
  · exact clip68_13
  · exact clip68_14
  · exact clip68_15

end T17.Maps.Walk
