import T17.MapWalkDash
import T17.MapWalkSlice64

/-! Original block 64, with 110 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active64 : List ℕ := [0x8e10000000000200b4496ce009805000, 0x303000000000008042000408000000, 0xc090000040f6800204000000000480e4, 0x306200041b08e00a6c01200712600dd8, 0x0, 0x0, 0x800000000000000000000000000000, 0x4000000420000800000040040, 0x0, 0x0, 0x6000000, 0x60002012000000020010000000000, 0x800000000, 0x0, 0x4000000000000000000000000000, 0x200000001000000000000000000000]
theorem clip64_0 : secondTest 128 (rows64.getD 0 0) 231369398321069846298526886404737226753 188833452151194620652121090549981663232 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip64_1 : secondTest 128 (rows64.getD 1 0) 85320877932413771645476309584750575616 250203804870647015591762694496059392 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip64_2 : secondTest 128 (rows64.getD 2 0) 256291778030473293972804501604860862692 255959465958437903656322156058756022500 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip64_3 : secondTest 128 (rows64.getD 3 0) 64311789215091849738111452180371213784 64311789215091849738111452180304104920 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip64_4 : secondTest 128 (rows64.getD 4 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip64_5 : secondTest 128 (rows64.getD 5 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip64_6 : secondTest 128 (rows64.getD 6 0) 664614078825810319282675574607183872 664613997892457936451903530140172288 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip64_7 : secondTest 128 (rows64.getD 7 0) 950737951462444277019684634689 316912651274542599976494825536 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip64_8 : secondTest 128 (rows64.getD 8 0) 1329227995784915872903807060280344576 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip64_9 : secondTest 128 (rows64.getD 9 0) 9216 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip64_10 : secondTest 128 (rows64.getD 10 0) 281475212640256 100663296 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip64_11 : secondTest 128 (rows64.getD 11 0) 31153939955704630358442616098390016 31153939955704630357879666144968704 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip64_12 : secondTest 128 (rows64.getD 12 0) 140771848093696 34359738368 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip64_13 : secondTest 128 (rows64.getD 13 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip64_14 : secondTest 128 (rows64.getD 14 0) 1298074214633706907132624082305024 1298074214633706907132624082305024 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip64_15 : secondTest 128 (rows64.getD 15 0) 830770032686115690137516472876924928 166153499492457297226809949330341888 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim64 : trimmed high64 kept64 active64 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip64_0
  · exact clip64_1
  · exact clip64_2
  · exact clip64_3
  · exact clip64_4
  · exact clip64_5
  · exact clip64_6
  · exact clip64_7
  · exact clip64_8
  · exact clip64_9
  · exact clip64_10
  · exact clip64_11
  · exact clip64_12
  · exact clip64_13
  · exact clip64_14
  · exact clip64_15

end T17.Maps.Walk
