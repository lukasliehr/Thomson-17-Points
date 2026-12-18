import T17.MapWalkDash
import T17.MapWalkSlice14

/-! Original block 14, with 292 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active14 : List ℕ := [0xb4208000000000000000000000, 0xf082202f082000000000000, 0x71000000002863880246388050104000, 0x7842104084402b18e2078c, 0x0, 0x4000000000000000000000000, 0x108a2001e104600f21100000000, 0x5a13903000000584720078cec00000, 0x3000000000000, 0x1001001, 0x8c100194980000000000000000000000, 0x80043b0b6e60381c00a19c0021160014, 0x87d97db006e1773fc0f8012c6fddfe06, 0xcb000000000000005a21983f02004075, 0xf001002c68060d600f, 0x0]
theorem clip14_0 : secondTest 128 (rows14.getD 0 0) 14905581456927088789490665259008 14271127515386774481571466444800 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip14_1 : secondTest 128 (rows14.getD 1 0) 337499305428578397583344822265053184 4652107168561413095700824064 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip14_2 : secondTest 128 (rows14.getD 2 0) 150202763523899063199712881335960944640 150202763523744320694117661658238173184 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip14_3 : secondTest 128 (rows14.getD 3 0) 454868102606530507861792716 145383074338441346100103052 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip14_4 : secondTest 128 (rows14.getD 4 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip14_5 : secondTest 128 (rows14.getD 5 0) 94470710244058624974490683853242368 316912650057057350374175801344 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip14_6 : secondTest 128 (rows14.getD 6 0) 914660045081079178886010556645376 20966371617328029714835209977856 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip14_7 : secondTest 128 (rows14.getD 7 0) 489121733778622738110837830956613632 467703506761286495572387884286607360 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip14_8 : secondTest 128 (rows14.getD 8 0) 221370956437002387456 844424930131968 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip14_9 : secondTest 128 (rows14.getD 9 0) 27021597781004289 16781313 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip14_10 : secondTest 128 (rows14.getD 10 0) 186673489525352165927774702599869038592 186175028214844156704226314618438418432 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip14_11 : secondTest 128 (rows14.getD 11 0) 255235040059802784989209660671393136660 170163150215739447075772477838126874644 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip14_12 : secondTest 128 (rows14.getD 12 0) 180741210601177115553990238942558813702 180575057096752240912734045959446461958 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip14_13 : secondTest 128 (rows14.getD 13 0) 291100931076896576174734334847522721015 269833283144337922205967472770938847349 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip14_14 : secondTest 128 (rows14.getD 14 0) 9149855325926718268495 4427290684109620076559 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip14_15 : secondTest 128 (rows14.getD 15 0) 42535295865117307932921825928971026432 0 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim14 : trimmed high14 kept14 active14 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip14_0
  · exact clip14_1
  · exact clip14_2
  · exact clip14_3
  · exact clip14_4
  · exact clip14_5
  · exact clip14_6
  · exact clip14_7
  · exact clip14_8
  · exact clip14_9
  · exact clip14_10
  · exact clip14_11
  · exact clip14_12
  · exact clip14_13
  · exact clip14_14
  · exact clip14_15

end T17.Maps.Walk
