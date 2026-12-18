import T17.MapWalkDash
import T17.MapWalkSlice72

/-! Original block 72, with 64 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active72 : List ℕ := [0x8000000000000, 0x4002000000000080000000000000, 0x8000000000010000020, 0x1000100000000000000000000000020, 0x800000000000000080000000000000, 0x100000, 0x0, 0x2000010424000000000000200000, 0x0, 0x10000400800800000, 0x20000006800, 0x0, 0x80000000000000000000000000000, 0xa20000400000337000024000, 0xa0010311000800000018d00c00000, 0x10000100004000025000001000020000]
theorem clip72_0 : secondTest 128 (rows72.getD 0 0) 10384593717372034289294939349123072 2251799813685248 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip72_1 : secondTest 128 (rows72.getD 1 0) 6490529529493710818434882270658560 1298232670958735471836608189169664 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip72_2 : secondTest 128 (rows72.getD 2 0) 113336795588871753564464 37778931862957430145056 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip72_3 : secondTest 128 (rows72.getD 3 0) 1329248278194519524574235405582336032 1329248278194519524574231007531630624 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip72_4 : secondTest 128 (rows72.getD 4 0) 664613997892457936487932602037043200 664613997892457936487932327159136256 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip72_5 : secondTest 128 (rows72.getD 5 0) 83076749736595020988350898434998272 1048576 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip72_6 : secondTest 128 (rows72.getD 6 0) 2305843009213694020 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip72_7 : secondTest 128 (rows72.getD 7 0) 649037421807571746753758746378240 649037421807571746753204694548480 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip72_8 : secondTest 128 (rows72.getD 8 0) 10633823966279326983230456482242756608 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip72_9 : secondTest 128 (rows72.getD 9 0) 1267650600246676215973525061632 18446814476821856256 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip72_10 : secondTest 128 (rows72.getD 10 0) 283673999992832 2199023282176 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip72_11 : secondTest 128 (rows72.getD 11 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip72_12 : secondTest 128 (rows72.getD 12 0) 41538374868278621028243970633760768 41538374868278621028243970633760768 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip72_13 : secondTest 128 (rows72.getD 13 0) 50136572771649582805001846784 50136572771649578406955335680 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip72_14 : secondTest 128 (rows72.getD 14 0) 171527852523163771567780967824687628288 51924251420059160057692034242183168 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip72_15 : secondTest 128 (rows72.getD 15 0) 21270355713546898626243040201209413632 21267668215045628913244768918090940416 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim72 : trimmed high72 kept72 active72 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip72_0
  · exact clip72_1
  · exact clip72_2
  · exact clip72_3
  · exact clip72_4
  · exact clip72_5
  · exact clip72_6
  · exact clip72_7
  · exact clip72_8
  · exact clip72_9
  · exact clip72_10
  · exact clip72_11
  · exact clip72_12
  · exact clip72_13
  · exact clip72_14
  · exact clip72_15

end T17.Maps.Walk
