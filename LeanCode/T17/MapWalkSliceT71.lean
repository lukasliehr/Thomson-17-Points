import T17.MapWalkDash
import T17.MapWalkSlice71

/-! Original block 71, with 89 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active71 : List ℕ := [0x0, 0x800000000000, 0x2000000000020000000, 0x1800000000000000000000, 0x200000000200c00, 0x20000000000000400018040, 0x400000140064008000040, 0x32802010cb0000000000000000000000, 0x20000000600008000006080000, 0x1000000000000000000000, 0x2c50001dc0a00c2000000000000000, 0x28000000000000000000000000003002, 0x400000000000000000000, 0x1000090a00000000000082280000000, 0x108024000000, 0x40062110200300000000002800050]
theorem clip71_0 : secondTest 128 (rows71.getD 0 0) 2305843009213693952 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip71_1 : secondTest 128 (rows71.getD 1 0) 140737488355328 140737488355328 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip71_2 : secondTest 128 (rows71.getD 2 0) 9444732965739827298432 9444732965739827298304 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip71_3 : secondTest 128 (rows71.getD 3 0) 29014219670751100192948224 29014219670751100192948224 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip71_4 : secondTest 128 (rows71.getD 4 0) 144115188078283776 144115188077956096 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip71_5 : secondTest 128 (rows71.getD 5 0) 83076755307306326753374756373889088 618970019642690154629529664 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip71_6 : secondTest 128 (rows71.getD 6 0) 15111572835261729581563968 4835703368537381328126016 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip71_7 : secondTest 128 (rows71.getD 7 0) 67126989307101793123719371837579198464 67126664154721625657058273304032313344 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip71_8 : secondTest 128 (rows71.getD 8 0) 23768448907165918557355794513922 2535301202227348485869438238720 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip71_9 : secondTest 128 (rows71.getD 9 0) 1947111341383135331336411085275152 19342813113834066795298816 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip71_10 : secondTest 128 (rows71.getD 10 0) 230083742981132014453877390243266560 230083663751759393778304450113306624 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip71_11 : secondTest 128 (rows71.getD 11 0) 54498347827181550789056089471494139906 53169119831396634916152282411213795330 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip71_12 : secondTest 128 (rows71.getD 12 0) 2480715781849219066497073176 4835703278458516698824704 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip71_13 : secondTest 128 (rows71.getD 13 0) 1993853452359938023273202071250141184 1329239454157919498383640470843555840 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip71_14 : secondTest 128 (rows71.getD 14 0) 18142680055810 18142545838080 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip71_15 : secondTest 128 (rows71.getD 15 0) 20777273970379681051582537643589716 20776957057729612465017117395124304 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim71 : trimmed high71 kept71 active71 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip71_0
  · exact clip71_1
  · exact clip71_2
  · exact clip71_3
  · exact clip71_4
  · exact clip71_5
  · exact clip71_6
  · exact clip71_7
  · exact clip71_8
  · exact clip71_9
  · exact clip71_10
  · exact clip71_11
  · exact clip71_12
  · exact clip71_13
  · exact clip71_14
  · exact clip71_15

end T17.Maps.Walk
