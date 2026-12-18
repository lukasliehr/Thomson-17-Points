import T17.MapWalkBlocks
/-! Original block 13, with 295 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept13 : List ℕ := [0x4200166339c166339c00c00000089888, 0x44636080c4c2998199c670b36, 0x0, 0x1244310000000000000000000, 0x54880910800000000000, 0x4d90002447000, 0x41881000c0f008c030002c81e0, 0x97a7c0622443310000, 0x20000000188191000000000000000000, 0x72200000003100040000000000010260, 0xf8000001000000000000000000000000, 0xfc673301e000000020000000921e0c74, 0x80fc0a00000000001df17980c561fc01, 0x45000f000000000f8b047f, 0x99901a66000000000, 0x63400000010000660000100000]
theorem veto13_0 : veto 128 (rows13.getD 0 0) 87729501796278267736978703166061713544 = true := by decide +kernel
theorem veto13_1 : veto 128 (rows13.getD 1 0) 338641920744591571858714200886 = true := by decide +kernel
theorem veto13_2 : veto 128 (rows13.getD 2 0) 0 = true := by decide +kernel
theorem veto13_3 : veto 128 (rows13.getD 3 0) 90450696455610666136664801280 = true := by decide +kernel
theorem veto13_4 : veto 128 (rows13.getD 4 0) 399188194917758154047488 = true := by decide +kernel
theorem veto13_5 : veto 128 (rows13.getD 5 0) 1364493968109568 = true := by decide +kernel
theorem veto13_6 : veto 128 (rows13.getD 6 0) 5191939871135069854827266474464 = true := by decide +kernel
theorem veto13_7 : veto 128 (rows13.getD 7 0) 2797546124437890334720 = true := by decide +kernel
theorem veto13_8 : veto 128 (rows13.getD 8 0) 42535295872701584342504410840458854400 = true := by decide +kernel
theorem veto13_9 : veto 128 (rows13.getD 9 0) 151698145019012761434095073878893199968 = true := by decide +kernel
theorem veto13_10 : veto 128 (rows13.getD 10 0) 329648543033887298994408488543069405184 = true := by decide +kernel
theorem veto13_11 : veto 128 (rows13.getD 11 0) 335501296065670478169241117621932133492 = true := by decide +kernel
theorem veto13_12 : veto 128 (rows13.getD 12 0) 171449845092916044812938867553821916161 = true := by decide +kernel
theorem veto13_13 : veto 128 (rows13.getD 13 0) 83416158254570518958769279 = true := by decide +kernel
theorem veto13_14 : veto 128 (rows13.getD 14 0) 177045972957412720640 = true := by decide +kernel
theorem veto13_15 : veto 128 (rows13.getD 15 0) 7863395129559182362383133704192 = true := by decide +kernel

theorem served13 : Served high13 kept13 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto13_0
  · exact veto13_1
  · exact veto13_2
  · exact veto13_3
  · exact veto13_4
  · exact veto13_5
  · exact veto13_6
  · exact veto13_7
  · exact veto13_8
  · exact veto13_9
  · exact veto13_10
  · exact veto13_11
  · exact veto13_12
  · exact veto13_13
  · exact veto13_14
  · exact veto13_15

end T17.Maps.Walk
