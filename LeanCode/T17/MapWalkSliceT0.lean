import T17.MapWalkDash
import T17.MapWalkSlice0

/-! Original block 0, with 0 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active0 : List ℕ := [0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
theorem clip0_0 : secondTest 128 (rows0.getD 0 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip0_1 : secondTest 128 (rows0.getD 1 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip0_2 : secondTest 128 (rows0.getD 2 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip0_3 : secondTest 128 (rows0.getD 3 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip0_4 : secondTest 128 (rows0.getD 4 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip0_5 : secondTest 128 (rows0.getD 5 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip0_6 : secondTest 128 (rows0.getD 6 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip0_7 : secondTest 128 (rows0.getD 7 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip0_8 : secondTest 128 (rows0.getD 8 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip0_9 : secondTest 128 (rows0.getD 9 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip0_10 : secondTest 128 (rows0.getD 10 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip0_11 : secondTest 128 (rows0.getD 11 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip0_12 : secondTest 128 (rows0.getD 12 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip0_13 : secondTest 128 (rows0.getD 13 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip0_14 : secondTest 128 (rows0.getD 14 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip0_15 : secondTest 128 (rows0.getD 15 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim0 : trimmed high0 kept0 active0 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip0_0
  · exact clip0_1
  · exact clip0_2
  · exact clip0_3
  · exact clip0_4
  · exact clip0_5
  · exact clip0_6
  · exact clip0_7
  · exact clip0_8
  · exact clip0_9
  · exact clip0_10
  · exact clip0_11
  · exact clip0_12
  · exact clip0_13
  · exact clip0_14
  · exact clip0_15

end T17.Maps.Walk
