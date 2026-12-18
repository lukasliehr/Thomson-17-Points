import T17.MapWalkDash
import T17.MapWalkSlice13

/-! Original block 13, with 192 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active13 : List ℕ := [0x42000442318040218c00400000000000, 0x40432080c4c2988198c660216, 0x0, 0x244210000000000000000000, 0x54880810800000000000, 0x4010002042000, 0x1001000008000400000000020, 0x97a7c0222443310000, 0x20000000088191000000000000000000, 0x22000000002100000000000000000260, 0x50000000000000000000000000000000, 0xfc663300000000002000000092060474, 0xfc0000000000000df17980c5017401, 0x41000f000000000f8b001b, 0x99900000000000000, 0x21400000000000460000000000]
theorem clip13_0 : secondTest 128 (rows13.getD 0 0) 87729501796278267736978703166061713544 87729134095821398996221415467048239104 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip13_1 : secondTest 128 (rows13.getD 1 0) 338641920744591571858714200886 318211074393104321213725278742 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip13_2 : secondTest 128 (rows13.getD 2 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip13_3 : secondTest 128 (rows13.getD 3 0) 90450696455610666136664801280 11221325015526713913946144768 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip13_4 : secondTest 128 (rows13.getD 4 0) 399188194917758154047488 399188122860164116119552 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip13_5 : secondTest 128 (rows13.getD 5 0) 1364493968109568 1126999452295168 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip13_6 : secondTest 128 (rows13.getD 6 0) 5191939871135069854827266474464 79247505336601614065938202656 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip13_7 : secondTest 128 (rows13.getD 7 0) 2797546124437890334720 2797546054069146157056 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip13_8 : secondTest 128 (rows13.getD 8 0) 42535295872701584342504410840458854400 42535295867749824185362889740862357504 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip13_9 : secondTest 128 (rows13.getD 9 0) 151698145019012761434095073878893199968 45193751856727034230776722812297020000 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip13_10 : secondTest 128 (rows13.getD 10 0) 329648543033887298994408488543069405184 106338239662793269832304564822427566080 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip13_11 : secondTest 128 (rows13.getD 11 0) 335501296065670478169241117621932133492 335496103620259138627366954137706431604 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip13_12 : secondTest 128 (rows13.getD 12 0) 171449845092916044812938867553821916161 1308458808350776563394402860811777025 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip13_13 : secondTest 128 (rows13.getD 13 0) 83416158254570518958769279 78580454976112002259943451 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip13_14 : secondTest 128 (rows13.getD 14 0) 177045972957412720640 177045508551188938752 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip13_15 : secondTest 128 (rows13.getD 15 0) 7863395129559182362383133704192 2634336403599289301951150292992 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim13 : trimmed high13 kept13 active13 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip13_0
  · exact clip13_1
  · exact clip13_2
  · exact clip13_3
  · exact clip13_4
  · exact clip13_5
  · exact clip13_6
  · exact clip13_7
  · exact clip13_8
  · exact clip13_9
  · exact clip13_10
  · exact clip13_11
  · exact clip13_12
  · exact clip13_13
  · exact clip13_14
  · exact clip13_15

end T17.Maps.Walk
