import T17.MapWalkBlocks
/-! Original block 39, with 330 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept39 : List ℕ := [0x223b9985ff388004400ff20e6cd9f3bf, 0x200ab4013c00980df3813818c37f798, 0xf001c0fbc9097300083a11b44a040000, 0xb108405840113200a231ef27bbf0, 0x18138323420027c4524203be9071b0, 0x0, 0x0, 0x0, 0x0, 0x1040000000400300000000, 0x0, 0x800000000005c2d29000000000000, 0x1000020000000000404000000, 0x2800001036000585c647ca605011d800, 0xc2f325995a021453b0000000b0400c1, 0x8000010100000000000000010000000]
theorem veto39_0 : veto 128 (rows39.getD 0 0) 45503211196342649503198872858623865791 = true := by decide +kernel
theorem veto39_1 : veto 128 (rows39.getD 1 0) 2661929360326830916905494972565288856 = true := by decide +kernel
theorem veto39_2 : veto 128 (rows39.getD 2 0) 319023825456368946904817585067829493760 = true := by decide +kernel
theorem veto39_3 : veto 128 (rows39.getD 3 0) 3590640238875109124522125191265264 = true := by decide +kernel
theorem veto39_4 : veto 128 (rows39.getD 4 0) 125010880188359794862115432877289904 = true := by decide +kernel
theorem veto39_5 : veto 128 (rows39.getD 5 0) 0 = true := by decide +kernel
theorem veto39_6 : veto 128 (rows39.getD 6 0) 0 = true := by decide +kernel
theorem veto39_7 : veto 128 (rows39.getD 7 0) 0 = true := by decide +kernel
theorem veto39_8 : veto 128 (rows39.getD 8 0) 0 = true := by decide +kernel
theorem veto39_9 : veto 128 (rows39.getD 9 0) 19645044568808105718054912 = true := by decide +kernel
theorem veto39_10 : veto 128 (rows39.getD 10 0) 0 = true := by decide +kernel
theorem veto39_11 : veto 128 (rows39.getD 11 0) 41538374868280321382830957664403456 = true := by decide +kernel
theorem veto39_12 : veto 128 (rows39.getD 12 0) 79228313629991789439437766656 = true := by decide +kernel
theorem veto39_13 : veto 128 (rows39.getD 13 0) 53169121115759451754271304628516804608 = true := by decide +kernel
theorem veto39_14 : veto 128 (rows39.getD 14 0) 16195795119863625436123290979432399041 = true := by decide +kernel
theorem veto39_15 : veto 128 (rows39.getD 15 0) 10633825238881687368601379078810894336 = true := by decide +kernel

theorem served39 : Served high39 kept39 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto39_0
  · exact veto39_1
  · exact veto39_2
  · exact veto39_3
  · exact veto39_4
  · exact veto39_5
  · exact veto39_6
  · exact veto39_7
  · exact veto39_8
  · exact veto39_9
  · exact veto39_10
  · exact veto39_11
  · exact veto39_12
  · exact veto39_13
  · exact veto39_14
  · exact veto39_15

end T17.Maps.Walk
