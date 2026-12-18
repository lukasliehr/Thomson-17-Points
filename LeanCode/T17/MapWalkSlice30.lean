import T17.MapWalkBlocks
/-! Original block 30, with 486 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept30 : List ℕ := [0x34800000000870700000001cc000, 0x7606747f0b1d040a3c40340000, 0x87df0f01efa07821a1c3c000c08000, 0xffe38726f8000000006f819680000000, 0xe7e8ff000006001e700800007971fb18, 0x1c1c0080000200000ff1e7df8f8fcf3, 0x3000006fe0de800000309cf948a8f07, 0x3dccf73e00007fc210005073f23d6004, 0x17ce7f1ef1cf49e00807b9fff, 0x0, 0x0, 0x1981da00000000, 0x9800c00a000000, 0x9978081f4000000d936b2e0000268368, 0x602c5c20106bcf1bc3c50c00000de3f, 0x20000000200000000000]
theorem veto30_0 : veto 128 (rows30.getD 0 0) 1064826504191868373185550010335232 = true := by decide +kernel
theorem veto30_1 : veto 128 (rows30.getD 1 0) 9350920922082743520071446167552 = true := by decide +kernel
theorem veto30_2 : veto 128 (rows30.getD 2 0) 705484242265429841700443878416482304 = true := by decide +kernel
theorem veto30_3 : veto 128 (rows30.getD 3 0) 340134531524759904415424247721367699456 = true := by decide +kernel
theorem veto30_4 : veto 128 (rows30.getD 4 0) 308261451911951831942949324942650506008 = true := by decide +kernel
theorem veto30_5 : veto 128 (rows30.getD 5 0) 2335236145951489955845552946523208947 = true := by decide +kernel
theorem veto30_6 : veto 128 (rows30.getD 6 0) 3987684541349726823598965347245002503 = true := by decide +kernel
theorem veto30_7 : veto 128 (rows30.getD 7 0) 82147150969339754250700782407172055044 = true := by decide +kernel
theorem veto30_8 : veto 128 (rows30.getD 8 0) 117884708097622776908225421311 = true := by decide +kernel
theorem veto30_9 : veto 128 (rows30.getD 9 0) 0 = true := by decide +kernel
theorem veto30_10 : veto 128 (rows30.getD 10 0) 0 = true := by decide +kernel
theorem veto30_11 : veto 128 (rows30.getD 11 0) 7179647720620032 = true := by decide +kernel
theorem veto30_12 : veto 128 (rows30.getD 12 0) 42785021261512704 = true := by decide +kernel
theorem veto30_13 : veto 128 (rows30.getD 13 0) 203995123713273215904260388840502887272 = true := by decide +kernel
theorem veto30_14 : veto 128 (rows30.getD 14 0) 7989763573699642867901853174742441535 = true := by decide +kernel
theorem veto30_15 : veto 128 (rows30.getD 15 0) 151115727487013018927104 = true := by decide +kernel

theorem served30 : Served high30 kept30 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto30_0
  · exact veto30_1
  · exact veto30_2
  · exact veto30_3
  · exact veto30_4
  · exact veto30_5
  · exact veto30_6
  · exact veto30_7
  · exact veto30_8
  · exact veto30_9
  · exact veto30_10
  · exact veto30_11
  · exact veto30_12
  · exact veto30_13
  · exact veto30_14
  · exact veto30_15

end T17.Maps.Walk
