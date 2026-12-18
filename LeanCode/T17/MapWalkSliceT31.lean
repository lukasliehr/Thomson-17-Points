import T17.MapWalkDash
import T17.MapWalkSlice31

/-! Original block 31, with 213 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active31 : List ℕ := [0x800210000000000040000, 0x20005c393008c7d1e0e1d803a000000, 0x8000000000002633706f9bc71c, 0x1001400003a200097000e9b080, 0x1004000008040000000000000, 0x7000000000000e64303d17dfa000000, 0x4180800d3c81001a0200000660008, 0xe40000060000000000036820e8060e42, 0x16178, 0x800000000000000000000, 0x0, 0x0, 0x880000000000000, 0x40000, 0x0, 0xf2fd2ee8c0000c0c00403c0000000000]
theorem clip31_0 : secondTest 128 (rows31.getD 0 0) 9672015299471465813245952 9672015299471465813114880 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip31_1 : secondTest 128 (rows31.getD 1 0) 2658572898604500205653091918349860864 2658572898604500168759601571832004608 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip31_2 : secondTest 128 (rows31.getD 2 0) 10775030101939960955604458784540 10141204801825845964580742481692 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip31_3 : secondTest 128 (rows31.getD 3 0) 1268095494441596375404029539456 1268037456557519655664538464384 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip31_4 : secondTest 128 (rows31.getD 4 0) 79305609333824786210412822528 79305533775961060296089403392 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip31_5 : secondTest 128 (rows31.getD 5 0) 9304595970494415680778819609443696896 9304595970494415357906719939626008576 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip31_6 : secondTest 128 (rows31.getD 6 0) 62876103852648999225042224993992712 21256599345955181219292106648322056 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip31_7 : secondTest 128 (rows31.getD 7 0) 316439340224391390157320314414034193986 303063983514329794107654994220653350466 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip31_8 : secondTest 128 (rows31.getD 8 0) 125304 90488 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip31_9 : secondTest 128 (rows31.getD 9 0) 1267660271634786318530100854784 9671406556917033397649408 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip31_10 : secondTest 128 (rows31.getD 10 0) 2097152 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip31_11 : secondTest 128 (rows31.getD 11 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip31_12 : secondTest 128 (rows31.getD 12 0) 166153499475683452092146518853681152 612489549322387456 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip31_13 : secondTest 128 (rows31.getD 13 0) 1310720 262144 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip31_14 : secondTest 128 (rows31.getD 14 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip31_15 : secondTest 128 (rows31.getD 15 0) 322998162111310915801410722725258854400 322987777516355602694380404319514001408 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim31 : trimmed high31 kept31 active31 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip31_0
  · exact clip31_1
  · exact clip31_2
  · exact clip31_3
  · exact clip31_4
  · exact clip31_5
  · exact clip31_6
  · exact clip31_7
  · exact clip31_8
  · exact clip31_9
  · exact clip31_10
  · exact clip31_11
  · exact clip31_12
  · exact clip31_13
  · exact clip31_14
  · exact clip31_15

end T17.Maps.Walk
