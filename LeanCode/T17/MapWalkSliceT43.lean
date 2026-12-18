import T17.MapWalkDash
import T17.MapWalkSlice43

/-! Original block 43, with 217 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active43 : List ℕ := [0x10000086aa300000000000000, 0x8100040004c8000000000000000, 0x3c000780000000000000000000000, 0x4038000, 0xe00f000200000101000000000000, 0x28002000000000003318c00000000, 0xf639400b000004000000241b7ce18d40, 0x401410100000000000000080027ce, 0x2000000040d00000000000000000000, 0x2006000000000007158840, 0x1000000000000000000040000000020, 0x40121ce4000000000004003cc, 0x8c73000000144407ca00000000000000, 0x359806804330344c00000034c6079, 0x810000000000c00403800, 0xa12001e61016100000019000000050]
theorem clip43_0 : secondTest 128 (rows43.getD 0 0) 324768617586108425987482523279360 79228202260296460192100384768 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip43_1 : secondTest 128 (rows43.getD 1 0) 163606232964656381876721638473728 163527004802105224050980675387392 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip43_2 : secondTest 128 (rows43.getD 2 0) 20120188703029788038104370248679424 19471150357706782168397608208302080 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip43_3 : secondTest 128 (rows43.getD 3 0) 1441151880993685504 67338240 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip43_4 : secondTest 128 (rows43.getD 4 0) 4868966734567669857401037484195840 4544448176073539851596414811373568 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip43_5 : secondTest 128 (rows43.getD 5 0) 5329894151392926407743594494292919040 12980900602662097600900330206265344 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip43_6 : secondTest 128 (rows43.getD 6 0) 328630529123342458385175535973340122432 327287346829750230162443592451854798144 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip43_7 : secondTest 128 (rows43.getD 7 0) 20794662073752734890763928354170830 20794619983791399187834581783947214 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip43_8 : secondTest 128 (rows43.getD 8 0) 2658455992825905672387214112253280256 2658455992823487820747984574730993664 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip43_9 : secondTest 128 (rows43.getD 9 0) 38751739358428308746635840 38713960426565351580731456 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip43_10 : secondTest 128 (rows43.getD 10 0) 3987683987354747618711425578921099296 1329227995784915872903811458326855712 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip43_11 : secondTest 128 (rows43.getD 11 0) 396646060334517185394501485532 317263003607013070069995406284 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip43_12 : secondTest 128 (rows43.getD 12 0) 295729863726305493557941935808456949760 186689033548644227164809965748105510912 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip43_13 : secondTest 128 (rows43.getD 13 0) 17392356884182887996451362840539259 17392198426648933071698595251249273 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip43_14 : secondTest 128 (rows43.getD 14 0) 188970217178513973438330880 9746964420642999264884736 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip43_15 : secondTest 128 (rows43.getD 15 0) 170977792442234960854228002848731300048 836608981760585875145043717618925648 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim43 : trimmed high43 kept43 active43 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip43_0
  · exact clip43_1
  · exact clip43_2
  · exact clip43_3
  · exact clip43_4
  · exact clip43_5
  · exact clip43_6
  · exact clip43_7
  · exact clip43_8
  · exact clip43_9
  · exact clip43_10
  · exact clip43_11
  · exact clip43_12
  · exact clip43_13
  · exact clip43_14
  · exact clip43_15

end T17.Maps.Walk
