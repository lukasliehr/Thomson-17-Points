import T17.MapWalkDash
import T17.MapWalkSlice9

/-! Original block 9, with 19 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active9 : List ℕ := [0x0, 0x0, 0x0, 0x0, 0x0, 0x1900, 0x0, 0x0, 0x0, 0x40000011840000008000000000000, 0x40000000000000000000000000, 0x0, 0x0, 0x0, 0x0, 0x420140000120144]
theorem clip9_0 : secondTest 128 (rows9.getD 0 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip9_1 : secondTest 128 (rows9.getD 1 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip9_2 : secondTest 128 (rows9.getD 2 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip9_3 : secondTest 128 (rows9.getD 3 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip9_4 : secondTest 128 (rows9.getD 4 0) 10633823966279326983230456482242756608 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip9_5 : secondTest 128 (rows9.getD 5 0) 16783616 6400 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip9_6 : secondTest 128 (rows9.getD 6 0) 604462909807314587353088 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip9_7 : secondTest 128 (rows9.getD 7 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip9_8 : secondTest 128 (rows9.getD 8 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip9_9 : secondTest 128 (rows9.getD 9 0) 62307562641823855401495265307262976 20769187772940771463373611341971456 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip9_10 : secondTest 128 (rows9.getD 10 0) 491848432893275374263590488899584 5070602400912917605986812821504 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip9_11 : secondTest 128 (rows9.getD 11 0) 64 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip9_12 : secondTest 128 (rows9.getD 12 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip9_13 : secondTest 128 (rows9.getD 13 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip9_14 : secondTest 128 (rows9.getD 14 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip9_15 : secondTest 128 (rows9.getD 15 0) 315273964149670212 297259565640188228 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim9 : trimmed high9 kept9 active9 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip9_0
  · exact clip9_1
  · exact clip9_2
  · exact clip9_3
  · exact clip9_4
  · exact clip9_5
  · exact clip9_6
  · exact clip9_7
  · exact clip9_8
  · exact clip9_9
  · exact clip9_10
  · exact clip9_11
  · exact clip9_12
  · exact clip9_13
  · exact clip9_14
  · exact clip9_15

end T17.Maps.Walk
