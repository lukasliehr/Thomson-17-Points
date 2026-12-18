import T17.MapWalkDash
import T17.MapWalkSlice3

/-! Original block 3, with 3 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active3 : List ℕ := [0x80000000000000040010000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
theorem clip3_0 : secondTest 128 (rows3.getD 0 0) 170182721855144550981337928179757613056 41538374868278621046259468654870528 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip3_1 : secondTest 128 (rows3.getD 1 0) 262149 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip3_2 : secondTest 128 (rows3.getD 2 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip3_3 : secondTest 128 (rows3.getD 3 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip3_4 : secondTest 128 (rows3.getD 4 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip3_5 : secondTest 128 (rows3.getD 5 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip3_6 : secondTest 128 (rows3.getD 6 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip3_7 : secondTest 128 (rows3.getD 7 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip3_8 : secondTest 128 (rows3.getD 8 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip3_9 : secondTest 128 (rows3.getD 9 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip3_10 : secondTest 128 (rows3.getD 10 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip3_11 : secondTest 128 (rows3.getD 11 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip3_12 : secondTest 128 (rows3.getD 12 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip3_13 : secondTest 128 (rows3.getD 13 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip3_14 : secondTest 128 (rows3.getD 14 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip3_15 : secondTest 128 (rows3.getD 15 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim3 : trimmed high3 kept3 active3 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip3_0
  · exact clip3_1
  · exact clip3_2
  · exact clip3_3
  · exact clip3_4
  · exact clip3_5
  · exact clip3_6
  · exact clip3_7
  · exact clip3_8
  · exact clip3_9
  · exact clip3_10
  · exact clip3_11
  · exact clip3_12
  · exact clip3_13
  · exact clip3_14
  · exact clip3_15

end T17.Maps.Walk
