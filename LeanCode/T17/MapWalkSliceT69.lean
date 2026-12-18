import T17.MapWalkDash
import T17.MapWalkSlice69

/-! Original block 69, with 225 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active69 : List ℕ := [0x120a50000000000000000, 0x200b50000000, 0x200000000000010004a44900000000, 0x0, 0x8000000000000000000000000000000, 0x1f6e7f4830001800000000036f0, 0x19000020000000000000000000000, 0x384208000812002cc0c0880040018000, 0x180400800, 0x840004b000000e00000040000200, 0x9380cf8ffbda00000d8540800051f202, 0x1206019fe601000008000000000000, 0xd39a0400117047003e00380000000002, 0x80000000d0000000000000000000041a, 0x40010006000010000000b01000, 0x1027490000000014017009d12820200]
theorem clip69_0 : secondTest 128 (rows69.getD 0 0) 2477243200724245646789312832 1363085259838619897561088 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip69_1 : secondTest 128 (rows69.getD 1 0) 288265886140204160 35232958906368 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip69_2 : secondTest 128 (rows69.getD 2 0) 10799987606957847783759874315155406848 166153499473114502561026489591005184 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip69_3 : secondTest 128 (rows69.getD 3 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip69_4 : secondTest 128 (rows69.getD 4 0) 10633823966279327020123944629661859840 10633823966279326983230456482242756608 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip69_5 : secondTest 128 (rows69.getD 5 0) 121607790614165081781915304933106 39844324215959531494667695699696 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip69_6 : secondTest 128 (rows69.getD 6 0) 143112682782336206154061942523691008 8112964460430687812269037963968512 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip69_7 : secondTest 128 (rows69.getD 7 0) 74780270655500375436933136919159734272 74779621618393058288329413615067168768 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip69_8 : secondTest 128 (rows69.getD 8 0) 6446647296 6446647296 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip69_9 : secondTest 128 (rows69.getD 9 0) 55573816763086979769077379197046528 2677279518393005042322364421898752 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip69_10 : secondTest 128 (rows69.getD 10 0) 196065339244634570573996056680542106254 196065339244634569983697431572058862082 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip69_11 : secondTest 128 (rows69.getD 11 0) 21384596454855036318549512467957940352 93583166625585544074395517859135488 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip69_12 : secondTest 128 (rows69.getD 12 0) 281272044964749553713415682638210924610 281266801961867007395426302726558973954 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip69_13 : secondTest 128 (rows69.getD 13 0) 175458317505302813641373160395306435643 170141183524842113774527078010638566426 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip69_14 : secondTest 128 (rows69.getD 14 0) 5071531186508039945667824586888 5070911914256942351873047793664 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip69_15 : secondTest 128 (rows69.getD 15 0) 1347214690151554242946549710233666048 1341976757871411199059564095638471168 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim69 : trimmed high69 kept69 active69 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip69_0
  · exact clip69_1
  · exact clip69_2
  · exact clip69_3
  · exact clip69_4
  · exact clip69_5
  · exact clip69_6
  · exact clip69_7
  · exact clip69_8
  · exact clip69_9
  · exact clip69_10
  · exact clip69_11
  · exact clip69_12
  · exact clip69_13
  · exact clip69_14
  · exact clip69_15

end T17.Maps.Walk
