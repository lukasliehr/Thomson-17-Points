import T17.MapWalkDash
import T17.MapWalkSlice12

/-! Original block 12, with 138 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active12 : List ℕ := [0x1300088000000000000000000000000, 0x640000000000000000000000000c0000, 0x24000000080480c002d0000000004c00, 0x80000000007c301182d4000002400000, 0xf4, 0x400004584200000000000000, 0x1241040000000000000000000000, 0x18000023618, 0x46e38c000000800000000000000000, 0x80000430800000000000000000003000, 0x20000020800000000008986080004060, 0x47842000000000000200, 0x0, 0x21000000000000000000000000000000, 0x1000442160040311005, 0x8c42000a2108400402100000000000]
theorem clip12_0 : secondTest 128 (rows12.getD 0 0) 4257694357484985623873594899025625088 1578469020024689539023183606060154880 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip12_1 : secondTest 128 (rows12.getD 1 0) 134252027574276503163284513088315655168 132922799578491587290380706028035244032 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip12_2 : secondTest 128 (rows12.getD 2 0) 47852207856929204970221022296638803200 47852207850738295211273604686642433024 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip12_3 : secondTest 128 (rows12.getD 3 0) 170141183460621793564760000915943981056 170141183460619365529932504649611345920 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip12_4 : secondTest 128 (rows12.getD 4 0) 246 244 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip12_5 : secondTest 128 (rows12.getD 5 0) 21926393996939709822580373323776 19807061146101295569910628352 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip12_6 : secondTest 128 (rows12.getD 6 0) 370392897694225063630092866945024 370234441369196534954905779044352 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip12_7 : secondTest 128 (rows12.getD 7 0) 75557863727580770874904 1649267586584 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip12_8 : secondTest 128 (rows12.getD 8 0) 1863783260482516173198434630077775872 368075979020221221373875300062986240 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip12_9 : secondTest 128 (rows12.getD 9 0) 170185889813029743358852325816725155840 170141268432673528280189372791770853376 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip12_10 : secondTest 128 (rows12.getD 10 0) 42535465769911819772796284992762173536 42535298440032589646515217059194880096 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip12_11 : secondTest 128 (rows12.getD 11 0) 337872870297073361228312 337725296344483684680192 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip12_12 : secondTest 128 (rows12.getD 12 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip12_13 : secondTest 128 (rows12.getD 13 0) 67790627785030709518094160074297573376 43864523860902223805825632989251371008 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip12_14 : secondTest 128 (rows12.getD 14 0) 5199326957684269583020037 4722673314784592596997 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip12_15 : secondTest 128 (rows12.getD 15 0) 3719674765288704225820474941598859264 728260202363500488315278047552995328 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim12 : trimmed high12 kept12 active12 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip12_0
  · exact clip12_1
  · exact clip12_2
  · exact clip12_3
  · exact clip12_4
  · exact clip12_5
  · exact clip12_6
  · exact clip12_7
  · exact clip12_8
  · exact clip12_9
  · exact clip12_10
  · exact clip12_11
  · exact clip12_12
  · exact clip12_13
  · exact clip12_14
  · exact clip12_15

end T17.Maps.Walk
