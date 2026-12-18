import T17.MapWalkDash
import T17.MapWalkSlice73

/-! Original block 73, with 17 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active73 : List ℕ := [0x110000000040000000000, 0x80000000000000000000000000000001, 0x8000000000000000000, 0x401000010000000000000008000000, 0x8000000000000000000000000000000, 0x200000000000000, 0x0, 0x100000000208000180000000000000]
theorem clip73_0 : secondTest 128 (rows73.getD 0 0) 85070591730236090129630027123358040064 1284483683344941544636416 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip73_1 : secondTest 128 (rows73.getD 1 0) 191450734851269030049244091701526528513 170141183460469231731687303715884105729 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip73_2 : secondTest 128 (rows73.getD 2 0) 47223664828696452136976 37778931862957161709568 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip73_3 : secondTest 128 (rows73.getD 3 0) 332631520362623735800176806929104896 332631517809372404774079989949661184 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip73_4 : secondTest 128 (rows73.getD 4 0) 10633823966279326983239463681497497600 10633823966279326983230456482242756608 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip73_5 : secondTest 128 (rows73.getD 5 0) 151115871567016722694144 144115188075855872 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip73_6 : secondTest 128 (rows73.getD 6 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip73_7 : secondTest 128 (rows73.getD 7 0) 43989138988149828179112683927433641984 83076749739012872735666547835535360 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim73 : trimmed high73 kept73 active73 := by
  intro i hi
  have he : i < 8 := hi
  interval_cases i
  · exact clip73_0
  · exact clip73_1
  · exact clip73_2
  · exact clip73_3
  · exact clip73_4
  · exact clip73_5
  · exact clip73_6
  · exact clip73_7

end T17.Maps.Walk
