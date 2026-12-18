import T17.MapWalkDash
import T17.MapWalkSlice1

/-! Original block 1, with 5 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active1 : List ℕ := [0x0, 0x0, 0x0, 0x0, 0x4000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1800004800000000000000000000000]
theorem clip1_0 : secondTest 128 (rows1.getD 0 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip1_1 : secondTest 128 (rows1.getD 1 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip1_2 : secondTest 128 (rows1.getD 2 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip1_3 : secondTest 128 (rows1.getD 3 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip1_4 : secondTest 128 (rows1.getD 4 0) 1125899906842624 1125899906842624 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip1_5 : secondTest 128 (rows1.getD 5 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip1_6 : secondTest 128 (rows1.getD 6 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip1_7 : secondTest 128 (rows1.getD 7 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip1_8 : secondTest 128 (rows1.getD 8 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip1_9 : secondTest 128 (rows1.getD 9 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip1_10 : secondTest 128 (rows1.getD 10 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip1_11 : secondTest 128 (rows1.getD 11 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip1_12 : secondTest 128 (rows1.getD 12 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip1_13 : secondTest 128 (rows1.getD 13 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip1_14 : secondTest 128 (rows1.getD 14 0) 10633823966279326983230456482242756608 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip1_15 : secondTest 128 (rows1.getD 15 0) 1993842350204105123545229761368293376 1993842350204105123545229761368293376 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim1 : trimmed high1 kept1 active1 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip1_0
  · exact clip1_1
  · exact clip1_2
  · exact clip1_3
  · exact clip1_4
  · exact clip1_5
  · exact clip1_6
  · exact clip1_7
  · exact clip1_8
  · exact clip1_9
  · exact clip1_10
  · exact clip1_11
  · exact clip1_12
  · exact clip1_13
  · exact clip1_14
  · exact clip1_15

end T17.Maps.Walk
