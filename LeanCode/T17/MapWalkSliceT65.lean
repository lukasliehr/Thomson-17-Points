import T17.MapWalkDash
import T17.MapWalkSlice65

/-! Original block 65, with 92 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active65 : List ℕ := [0x200000220b200000000, 0x19b810e88c0000000000000000000000, 0x80040000000000000000000000000000, 0x10000000008, 0x1800000, 0x100000000000000000, 0xb0003120004010020000000000000000, 0x800000000000000000000000258, 0x100080080000, 0x40800000, 0x0, 0x8001000000020000008000000100000, 0xb8800000000000105318110028082000, 0x40001040000000040000000005000fd5, 0x100000000000000000002, 0x80000000000000000001004000000000]
theorem clip65_0 : secondTest 128 (rows65.getD 0 0) 39299533871040103654096896 9444733564638120116224 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip65_1 : secondTest 128 (rows65.getD 1 0) 34190482268145468922711384334897512448 34186425459408568217286202311271514112 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip65_2 : secondTest 128 (rows65.getD 2 0) 175478864635994794690958175041918861312 170161952647903371042201425701200986112 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip65_3 : secondTest 128 (rows65.getD 3 0) 1099511627784 1099511627784 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip65_4 : secondTest 128 (rows65.getD 4 0) 25165824 25165824 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip65_5 : secondTest 128 (rows65.getD 5 0) 5070602401355639604493330415616 295147905179352825856 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip65_6 : secondTest 128 (rows65.getD 6 0) 239262035614734121137427490938598457344 233945123631594419866592169346983788544 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip65_7 : secondTest 128 (rows65.getD 7 0) 162279083869841929475976396276696 162259276829213363391578010288728 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip65_8 : secondTest 128 (rows65.getD 8 0) 17594334052352 17594334052352 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip65_9 : secondTest 128 (rows65.getD 9 0) 1216479488 1082130432 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip65_10 : secondTest 128 (rows65.getD 10 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip65_11 : secondTest 128 (rows65.getD 11 0) 10717225234571507156491430500217389568 10634148484833136525686943266724904960 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip65_12 : secondTest 128 (rows65.getD 12 0) 245252949816034048507757414956220817440 245242565222316978851887862198034767872 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip65_13 : secondTest 128 (rows65.getD 13 0) 85984807398962612473466634040846061559 85070921319390675279275017295697547221 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip65_14 : secondTest 128 (rows65.getD 14 0) 1208925820742728104806418 1208925819614629174706178 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip65_15 : secondTest 128 (rows65.getD 15 0) 171802719093977436844650026891340677152 170141183460469231731687585465738723328 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim65 : trimmed high65 kept65 active65 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip65_0
  · exact clip65_1
  · exact clip65_2
  · exact clip65_3
  · exact clip65_4
  · exact clip65_5
  · exact clip65_6
  · exact clip65_7
  · exact clip65_8
  · exact clip65_9
  · exact clip65_10
  · exact clip65_11
  · exact clip65_12
  · exact clip65_13
  · exact clip65_14
  · exact clip65_15

end T17.Maps.Walk
