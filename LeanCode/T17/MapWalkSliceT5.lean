import T17.MapWalkDash
import T17.MapWalkSlice5

/-! Original block 5, with 31 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active5 : List ℕ := [0x0, 0x220000000000000000000000000, 0x0, 0x8080040c00a001401000000000000, 0xa00500020000000000000000000000, 0x78010000000000000000008e, 0x0, 0x0, 0x0, 0x8000000000000000000000000000000, 0x980000000, 0x10000, 0x0, 0x0, 0x0, 0x0]
theorem clip5_0 : secondTest 128 (rows5.getD 0 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip5_1 : secondTest 128 (rows5.getD 1 0) 692141115630049133864625805197312 43100120407759799650887908982784 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip5_2 : secondTest 128 (rows5.getD 2 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip5_3 : secondTest 128 (rows5.getD 3 0) 124777403920866687486487538121607296 41700654184309445429990800761028608 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip5_4 : secondTest 128 (rows5.getD 4 0) 831032439435870218723242910892949504 830868910032560698559689286381207552 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip5_5 : secondTest 128 (rows5.getD 5 0) 37139410104381022876148433039 37139410104381022876148433038 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip5_6 : secondTest 128 (rows5.getD 6 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip5_7 : secondTest 128 (rows5.getD 7 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip5_8 : secondTest 128 (rows5.getD 8 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip5_9 : secondTest 128 (rows5.getD 9 0) 95704415696513942849074108340184809472 10633823966279326983230456482242756608 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip5_10 : secondTest 128 (rows5.getD 10 0) 40802189440 40802189312 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip5_11 : secondTest 128 (rows5.getD 11 0) 98304 65536 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip5_12 : secondTest 128 (rows5.getD 12 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip5_13 : secondTest 128 (rows5.getD 13 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip5_14 : secondTest 128 (rows5.getD 14 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip5_15 : secondTest 128 (rows5.getD 15 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim5 : trimmed high5 kept5 active5 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip5_0
  · exact clip5_1
  · exact clip5_2
  · exact clip5_3
  · exact clip5_4
  · exact clip5_5
  · exact clip5_6
  · exact clip5_7
  · exact clip5_8
  · exact clip5_9
  · exact clip5_10
  · exact clip5_11
  · exact clip5_12
  · exact clip5_13
  · exact clip5_14
  · exact clip5_15

end T17.Maps.Walk
