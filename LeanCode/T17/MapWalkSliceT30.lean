import T17.MapWalkDash
import T17.MapWalkSlice30

/-! Original block 30, with 416 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active30 : List ℕ := [0x34800000000870700000001cc000, 0x7604747e0b1d04023c40300000, 0x7df0701aba07801a1c3c000000000, 0xfba28526780000000067819680000000, 0xe7e8df000000000e300800007170f918, 0x1c180000000000000ff1e7df8e8fcf3, 0x2000006fe0de800000101cf040a8f07, 0x3cccf73e00007fc210004063f21d6000, 0x16467b1e71cf49e0080799dff, 0x0, 0x0, 0x980da00000000, 0x9800c00a000000, 0x9870081d0000000c832a060000260128, 0x602c5c20106bce1bc3c508000009e3a, 0x0]
theorem clip30_0 : secondTest 128 (rows30.getD 0 0) 1064826504191868373185550010335232 1064826504191868373185550010335232 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip30_1 : secondTest 128 (rows30.getD 1 0) 9350920922082743520071446167552 9350301947340734338268258107392 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip30_2 : secondTest 128 (rows30.getD 2 0) 705484242265429841700443878416482304 40869610465464833094201806818377728 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip30_3 : secondTest 128 (rows30.getD 3 0) 340134531524759904415424247721367699456 334480079641382188567479268727758782464 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip30_4 : secondTest 128 (rows30.getD 4 0) 308261451911951831942949324942650506008 308260802874837261234818479657646618904 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip30_5 : secondTest 128 (rows30.getD 5 0) 2335236145951489955845552946523208947 2333937437911405019096267745441414387 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip30_6 : secondTest 128 (rows30.getD 6 0) 3987684541349726823598965347245002503 2658456545564810950694586538493906695 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip30_7 : secondTest 128 (rows30.getD 7 0) 82147150969339754250700782407172055044 80817922973554838377796957685984092160 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip30_8 : secondTest 128 (rows30.getD 8 0) 117884708097622776908225421311 110302022977970966477498064383 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip30_9 : secondTest 128 (rows30.getD 9 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip30_10 : secondTest 128 (rows30.getD 10 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip30_11 : secondTest 128 (rows30.getD 11 0) 7179647720620032 2674948581621760 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip30_12 : secondTest 128 (rows30.getD 12 0) 42785021261512704 42785021261512704 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip30_13 : secondTest 128 (rows30.getD 13 0) 203995123713273215904260388840502887272 202624357164356655733615572791847158056 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip30_14 : secondTest 128 (rows30.getD 14 0) 7989763573699642867901853174742441535 7989763573699642572753947720511692346 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip30_15 : secondTest 128 (rows30.getD 15 0) 151115727487013018927104 0 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim30 : trimmed high30 kept30 active30 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip30_0
  · exact clip30_1
  · exact clip30_2
  · exact clip30_3
  · exact clip30_4
  · exact clip30_5
  · exact clip30_6
  · exact clip30_7
  · exact clip30_8
  · exact clip30_9
  · exact clip30_10
  · exact clip30_11
  · exact clip30_12
  · exact clip30_13
  · exact clip30_14
  · exact clip30_15

end T17.Maps.Walk
