import T17.MapWalkDash
import T17.MapWalkSlice4

/-! Original block 4, with 15 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active4 : List ℕ := [0x0, 0x0, 0x0, 0x0, 0x10000000000000000000000000, 0x0, 0x4000000000002000000000000, 0x0, 0x0, 0x180000000000000007600, 0x0, 0x0, 0x0, 0x8000000000000000c0000000000000, 0x0, 0x900000000000000000000000000]
theorem clip4_0 : secondTest 128 (rows4.getD 0 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip4_1 : secondTest 128 (rows4.getD 1 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip4_2 : secondTest 128 (rows4.getD 2 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip4_3 : secondTest 128 (rows4.getD 3 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip4_4 : secondTest 128 (rows4.getD 4 0) 1267650600228229401496703205376 1267650600228229401496703205376 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip4_5 : secondTest 128 (rows4.getD 5 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip4_6 : secondTest 128 (rows4.getD 6 0) 649354022384799044199240962146304 316912650057057913324129222656 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip4_7 : secondTest 128 (rows4.getD 7 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip4_8 : secondTest 128 (rows4.getD 8 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip4_9 : secondTest 128 (rows4.getD 9 0) 4231240368651756162283008 1813388729421943762089472 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip4_10 : secondTest 128 (rows4.getD 10 0) 633327287533568 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip4_11 : secondTest 128 (rows4.getD 11 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip4_12 : secondTest 128 (rows4.getD 12 0) 4835703278458516698824704 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip4_13 : secondTest 128 (rows4.getD 13 0) 1993841993677373809412005585762648064 664613997892457936505946725668618240 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip4_14 : secondTest 128 (rows4.getD 14 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip4_15 : secondTest 128 (rows4.getD 15 0) 192682891234690869027498887217152 182541686432865033815525261574144 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim4 : trimmed high4 kept4 active4 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip4_0
  · exact clip4_1
  · exact clip4_2
  · exact clip4_3
  · exact clip4_4
  · exact clip4_5
  · exact clip4_6
  · exact clip4_7
  · exact clip4_8
  · exact clip4_9
  · exact clip4_10
  · exact clip4_11
  · exact clip4_12
  · exact clip4_13
  · exact clip4_14
  · exact clip4_15

end T17.Maps.Walk
