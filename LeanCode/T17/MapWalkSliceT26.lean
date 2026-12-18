import T17.MapWalkDash
import T17.MapWalkSlice26

/-! Original block 26, with 147 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active26 : List ℕ := [0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x80000000000000000000000000000000, 0x9, 0x0, 0x2000000000000000000000000, 0x1c1e2011903c081013b0000001680000, 0x60080100002000000000000080430c40, 0x340f0371c760f828c4e081e0200003fe, 0x341010000000000003c510c3, 0xda2006a006502500c01000002a00080, 0xa6c00100003720000000000000000060]
theorem clip26_0 : secondTest 128 (rows26.getD 0 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip26_1 : secondTest 128 (rows26.getD 1 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip26_2 : secondTest 128 (rows26.getD 2 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip26_3 : secondTest 128 (rows26.getD 3 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip26_4 : secondTest 128 (rows26.getD 4 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip26_5 : secondTest 128 (rows26.getD 5 0) 151115727451828646903808 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip26_6 : secondTest 128 (rows26.getD 6 0) 212676479325586539664609129644855132160 170141183460469231731687303715884105728 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip26_7 : secondTest 128 (rows26.getD 7 0) 25 9 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip26_8 : secondTest 128 (rows26.getD 8 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip26_9 : secondTest 128 (rows26.getD 9 0) 158456551702119852930058158080 158456325028528675187087900672 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip26_10 : secondTest 128 (rows26.getD 10 0) 168968377356729975106341325068781223936 37374803216358183905058787646025236480 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip26_11 : secondTest 128 (rows26.getD 11 0) 127647458929174493979985828811901176912 127647446252668491697691813840540601408 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip26_12 : secondTest 128 (rows26.getD 12 0) 73268570834977981654161171648729908222 69197810095409568604382013814961341438 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip26_13 : secondTest 128 (rows26.getD 13 0) 830767514253142197358326007822881987 16112638881687503554870579395 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip26_14 : secondTest 128 (rows26.getD 14 0) 188262307895537093603364130653755999616 18121124434593887364709758890812637312 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip26_15 : secondTest 128 (rows26.getD 15 0) 244245745657399992568799007894948282486 221648788579610967494186507682254422112 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim26 : trimmed high26 kept26 active26 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip26_0
  · exact clip26_1
  · exact clip26_2
  · exact clip26_3
  · exact clip26_4
  · exact clip26_5
  · exact clip26_6
  · exact clip26_7
  · exact clip26_8
  · exact clip26_9
  · exact clip26_10
  · exact clip26_11
  · exact clip26_12
  · exact clip26_13
  · exact clip26_14
  · exact clip26_15

end T17.Maps.Walk
