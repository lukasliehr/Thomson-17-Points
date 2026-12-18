import T17.MapWalkBlocks
/-! Original block 71, with 144 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept71 : List ℕ := [0x2000000000000000, 0x800000000000, 0x2000000000020000080, 0x1800000000000000000000, 0x200000000250c00, 0x100000120004010000000600018040, 0xc80000140064018000040, 0x32803018cb0100000000000000000000, 0x12c000020600008838086484002, 0x6000001013020000800000000010, 0x2c50011dc1a04c2000000000000000, 0x29000000000000000000000000003002, 0x80400000000000000000018, 0x1800090a10010012000082380000000, 0x10802c000002, 0x4006611020030a000000002c00054]
theorem veto71_0 : veto 128 (rows71.getD 0 0) 2305843009213693952 = true := by decide +kernel
theorem veto71_1 : veto 128 (rows71.getD 1 0) 140737488355328 = true := by decide +kernel
theorem veto71_2 : veto 128 (rows71.getD 2 0) 9444732965739827298432 = true := by decide +kernel
theorem veto71_3 : veto 128 (rows71.getD 3 0) 29014219670751100192948224 = true := by decide +kernel
theorem veto71_4 : veto 128 (rows71.getD 4 0) 144115188078283776 = true := by decide +kernel
theorem veto71_5 : veto 128 (rows71.getD 5 0) 83076755307306326753374756373889088 = true := by decide +kernel
theorem veto71_6 : veto 128 (rows71.getD 6 0) 15111572835261729581563968 = true := by decide +kernel
theorem veto71_7 : veto 128 (rows71.getD 7 0) 67126989307101793123719371837579198464 = true := by decide +kernel
theorem veto71_8 : veto 128 (rows71.getD 8 0) 23768448907165918557355794513922 = true := by decide +kernel
theorem veto71_9 : veto 128 (rows71.getD 9 0) 1947111341383135331336411085275152 = true := by decide +kernel
theorem veto71_10 : veto 128 (rows71.getD 10 0) 230083742981132014453877390243266560 = true := by decide +kernel
theorem veto71_11 : veto 128 (rows71.getD 11 0) 54498347827181550789056089471494139906 = true := by decide +kernel
theorem veto71_12 : veto 128 (rows71.getD 12 0) 2480715781849219066497073176 = true := by decide +kernel
theorem veto71_13 : veto 128 (rows71.getD 13 0) 1993853452359938023273202071250141184 = true := by decide +kernel
theorem veto71_14 : veto 128 (rows71.getD 14 0) 18142680055810 = true := by decide +kernel
theorem veto71_15 : veto 128 (rows71.getD 15 0) 20777273970379681051582537643589716 = true := by decide +kernel

theorem served71 : Served high71 kept71 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto71_0
  · exact veto71_1
  · exact veto71_2
  · exact veto71_3
  · exact veto71_4
  · exact veto71_5
  · exact veto71_6
  · exact veto71_7
  · exact veto71_8
  · exact veto71_9
  · exact veto71_10
  · exact veto71_11
  · exact veto71_12
  · exact veto71_13
  · exact veto71_14
  · exact veto71_15

end T17.Maps.Walk
