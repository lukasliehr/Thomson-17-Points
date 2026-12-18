import T17.MapWalkDash
import T17.MapWalkSlice2

/-! Original block 2, with 5 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active2 : List ℕ := [0x0, 0x0, 0x0, 0x0, 0x0, 0x120000020000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x280000000000000000000000000]
theorem clip2_0 : secondTest 128 (rows2.getD 0 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip2_1 : secondTest 128 (rows2.getD 1 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip2_2 : secondTest 128 (rows2.getD 2 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip2_3 : secondTest 128 (rows2.getD 3 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip2_4 : secondTest 128 (rows2.getD 4 0) 570429440 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip2_5 : secondTest 128 (rows2.getD 5 0) 475447555597632035715301769216 332041395525795184640 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip2_6 : secondTest 128 (rows2.getD 6 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip2_7 : secondTest 128 (rows2.getD 7 0) 1237940039285380274899124224 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip2_8 : secondTest 128 (rows2.getD 8 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip2_9 : secondTest 128 (rows2.getD 9 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip2_10 : secondTest 128 (rows2.getD 10 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip2_11 : secondTest 128 (rows2.getD 11 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip2_12 : secondTest 128 (rows2.getD 12 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip2_13 : secondTest 128 (rows2.getD 13 0) 56686844538509452115968 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip2_14 : secondTest 128 (rows2.getD 14 0) 664082786653543858176 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip2_15 : secondTest 128 (rows2.getD 15 0) 57044277010270323067351644241920 50706024009129176059868128215040 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim2 : trimmed high2 kept2 active2 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip2_0
  · exact clip2_1
  · exact clip2_2
  · exact clip2_3
  · exact clip2_4
  · exact clip2_5
  · exact clip2_6
  · exact clip2_7
  · exact clip2_8
  · exact clip2_9
  · exact clip2_10
  · exact clip2_11
  · exact clip2_12
  · exact clip2_13
  · exact clip2_14
  · exact clip2_15

end T17.Maps.Walk
