import T17.MapWalkDash
import T17.MapWalkSlice11

/-! Original block 11, with 31 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active11 : List ℕ := [0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x200000002000000, 0x400000000000000000000000000, 0x20180100020001000000000000000000, 0x4000025, 0x21000000000000000000000000, 0x810b41, 0x400000000000000000000000000000, 0x10006c40000000000400, 0x40000000000000000000]
theorem clip11_0 : secondTest 128 (rows11.getD 0 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip11_1 : secondTest 128 (rows11.getD 1 0) 70368744177664 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip11_2 : secondTest 128 (rows11.getD 2 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip11_3 : secondTest 128 (rows11.getD 3 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip11_4 : secondTest 128 (rows11.getD 4 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip11_5 : secondTest 128 (rows11.getD 5 0) 121694457621910022543683507716096 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip11_6 : secondTest 128 (rows11.getD 6 0) 332388128584643574907647554075230208 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip11_7 : secondTest 128 (rows11.getD 7 0) 144537744171859968 144115188109410304 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip11_8 : secondTest 128 (rows11.getD 8 0) 405648192073033408478945025720320 81129638414606681695789005144064 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip11_9 : secondTest 128 (rows11.getD 9 0) 42659936343401481315979966667772919808 42659931272750722189686154795218370560 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip11_10 : secondTest 128 (rows11.getD 10 0) 67108909 67108901 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip11_11 : secondTest 128 (rows11.getD 11 0) 2614529362989746345412963336192 2614529362970723140586950361088 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip11_12 : secondTest 128 (rows11.getD 12 0) 11864897 8457025 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip11_13 : secondTest 128 (rows11.getD 13 0) 373845373814507589254195735703846912 332306998946228968225951765070086144 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip11_14 : secondTest 128 (rows11.getD 14 0) 226681463549056451085312 75565663960468929119232 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip11_15 : secondTest 128 (rows11.getD 15 0) 302231454903657293676544 302231454903657293676544 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim11 : trimmed high11 kept11 active11 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip11_0
  · exact clip11_1
  · exact clip11_2
  · exact clip11_3
  · exact clip11_4
  · exact clip11_5
  · exact clip11_6
  · exact clip11_7
  · exact clip11_8
  · exact clip11_9
  · exact clip11_10
  · exact clip11_11
  · exact clip11_12
  · exact clip11_13
  · exact clip11_14
  · exact clip11_15

end T17.Maps.Walk
