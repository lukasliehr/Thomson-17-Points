import T17.MapWalkDash
import T17.MapWalkSlice39

/-! Original block 39, with 252 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active39 : List ℕ := [0x223b9105df380004000df2024cd8f23d, 0x200a94013c00180cd3813818c37b390, 0xe000c0b341097300081810a44a040000, 0x91004058401130002231eb27bb70, 0x18120003400027441240031e9041b0, 0x0, 0x0, 0x0, 0x0, 0x1000000000000100000000, 0x0, 0x800000000005c2d29000000000000, 0x20000000000400000000, 0x34000185c647ca000001c800, 0xc2d3019918000403a0000000b040041, 0x10000000000000000010000000]
theorem clip39_0 : secondTest 128 (rows39.getD 0 0) 45503211196342649503198872858623865791 45503038785956893682195170772750234173 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip39_1 : secondTest 128 (rows39.getD 1 0) 2661929360326830916905494972565288856 2661888795507585833335747428218286992 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip39_2 : secondTest 128 (rows39.getD 2 0) 319023825456368946904817585067829493760 297750979480434095747983334207840845824 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip39_3 : secondTest 128 (rows39.getD 3 0) 3590640238875109124522125191265264 2940969306258141411999139167189872 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip39_4 : secondTest 128 (rows39.getD 4 0) 125010880188359794862115432877289904 124980208983528599399806636754223536 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip39_5 : secondTest 128 (rows39.getD 5 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip39_6 : secondTest 128 (rows39.getD 6 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip39_7 : secondTest 128 (rows39.getD 7 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip39_8 : secondTest 128 (rows39.getD 8 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip39_9 : secondTest 128 (rows39.getD 9 0) 19645044568808105718054912 19342813113834071090266112 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip39_10 : secondTest 128 (rows39.getD 10 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip39_11 : secondTest 128 (rows39.getD 11 0) 41538374868280321382830957664403456 41538374868280321382830957664403456 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip39_12 : secondTest 128 (rows39.getD 12 0) 79228313629991789439437766656 151115727451845826707456 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip39_13 : secondTest 128 (rows39.getD 13 0) 53169121115759451754271304628516804608 16093227700780998690909308928 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip39_14 : secondTest 128 (rows39.getD 14 0) 16195795119863625436123290979432399041 16185364889448165968695015036091105345 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip39_15 : secondTest 128 (rows39.getD 15 0) 10633825238881687368601379078810894336 1267650600228229401496971640832 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim39 : trimmed high39 kept39 active39 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip39_0
  · exact clip39_1
  · exact clip39_2
  · exact clip39_3
  · exact clip39_4
  · exact clip39_5
  · exact clip39_6
  · exact clip39_7
  · exact clip39_8
  · exact clip39_9
  · exact clip39_10
  · exact clip39_11
  · exact clip39_12
  · exact clip39_13
  · exact clip39_14
  · exact clip39_15

end T17.Maps.Walk
