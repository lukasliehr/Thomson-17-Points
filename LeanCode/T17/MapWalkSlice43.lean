import T17.MapWalkBlocks
/-! Original block 43, with 303 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept43 : List ℕ := [0x10032800086aa348000000002000, 0x8110040004e8000000000008000, 0x3e0007c000e000000000004000000, 0x140000000e03c000, 0xf00f000600000103000000000000, 0x402801200000020000b339c00000300, 0xf73bf00b000004000800241b7de18d40, 0x401418900000000000000080027ce, 0x2000000040f00000000004100000000, 0x200e000000000007558a40, 0x3000000000000000000040002000020, 0x501a1ee6020000000024003dc, 0xde7b80000014c70fee00000000000000, 0x35982680533034cc00200034c707b, 0x9c50000000020c00403800, 0x80a12001e614573000000193000000d0]
theorem veto43_0 : veto 128 (rows43.getD 0 0) 324768617586108425987482523279360 = true := by decide +kernel
theorem veto43_1 : veto 128 (rows43.getD 1 0) 163606232964656381876721638473728 = true := by decide +kernel
theorem veto43_2 : veto 128 (rows43.getD 2 0) 20120188703029788038104370248679424 = true := by decide +kernel
theorem veto43_3 : veto 128 (rows43.getD 3 0) 1441151880993685504 = true := by decide +kernel
theorem veto43_4 : veto 128 (rows43.getD 4 0) 4868966734567669857401037484195840 = true := by decide +kernel
theorem veto43_5 : veto 128 (rows43.getD 5 0) 5329894151392926407743594494292919040 = true := by decide +kernel
theorem veto43_6 : veto 128 (rows43.getD 6 0) 328630529123342458385175535973340122432 = true := by decide +kernel
theorem veto43_7 : veto 128 (rows43.getD 7 0) 20794662073752734890763928354170830 = true := by decide +kernel
theorem veto43_8 : veto 128 (rows43.getD 8 0) 2658455992825905672387214112253280256 = true := by decide +kernel
theorem veto43_9 : veto 128 (rows43.getD 9 0) 38751739358428308746635840 = true := by decide +kernel
theorem veto43_10 : veto 128 (rows43.getD 10 0) 3987683987354747618711425578921099296 = true := by decide +kernel
theorem veto43_11 : veto 128 (rows43.getD 11 0) 396646060334517185394501485532 = true := by decide +kernel
theorem veto43_12 : veto 128 (rows43.getD 12 0) 295729863726305493557941935808456949760 = true := by decide +kernel
theorem veto43_13 : veto 128 (rows43.getD 13 0) 17392356884182887996451362840539259 = true := by decide +kernel
theorem veto43_14 : veto 128 (rows43.getD 14 0) 188970217178513973438330880 = true := by decide +kernel
theorem veto43_15 : veto 128 (rows43.getD 15 0) 170977792442234960854228002848731300048 = true := by decide +kernel

theorem served43 : Served high43 kept43 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto43_0
  · exact veto43_1
  · exact veto43_2
  · exact veto43_3
  · exact veto43_4
  · exact veto43_5
  · exact veto43_6
  · exact veto43_7
  · exact veto43_8
  · exact veto43_9
  · exact veto43_10
  · exact veto43_11
  · exact veto43_12
  · exact veto43_13
  · exact veto43_14
  · exact veto43_15

end T17.Maps.Walk
