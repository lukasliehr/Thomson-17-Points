import T17.MapWalkDash
import T17.MapWalkSlice66

/-! Original block 66, with 148 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active66 : List ℕ := [0x200800001010040000024006d, 0xc000800f060100101036400000600000, 0x1024010200100000, 0x400000010000034006000000000000, 0x20040000000000001000041c00021c03, 0x800000050018040018049100168000, 0x281680480000000000, 0x400000000000011000000000000000, 0x331682000000c61000000, 0x0, 0x2000000000028000008000000160040, 0x28000000010008000000000c, 0x10000840000000000, 0x140700001081e007e000800000000100, 0x8040000000162000408000800000001, 0x2000a100000000]
theorem clip66_0 : secondTest 128 (rows66.getD 0 0) 793679143408636759297893861485 158611067551958219757944307821 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip66_1 : secondTest 128 (rows66.getD 1 0) 297749668456428001606993419873101553664 255214372529413672006374066468125933568 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip66_2 : secondTest 128 (rows66.getD 2 0) 2658455991569831746990940429338280000 1163055711871041536 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip66_3 : secondTest 128 (rows66.getD 3 0) 332399537749540143768409297987371008 332306999255714038000903923211173888 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip66_4 : secondTest 128 (rows66.getD 4 0) 42556065052551456689321910045235092995 42556065052551447244588873937200487427 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip66_5 : secondTest 128 (rows66.getD 5 0) 2330046150742607498096579318908354560 664613999439996396147954460346712064 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip66_6 : secondTest 128 (rows66.getD 6 0) 1329227995784916612395367251818053696 739491137979072643072 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip66_7 : secondTest 128 (rows66.getD 7 0) 332306998946228987825617343386550272 332306998946228987825617343386484736 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip66_8 : secondTest 128 (rows66.getD 8 0) 21641495841678222106357924469900574720 3860094183731228313649152 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip66_9 : secondTest 128 (rows66.getD 9 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip66_10 : secondTest 128 (rows66.getD 10 0) 2658455991570020640469180706184364096 2658455991570020640469180706184364096 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip66_11 : secondTest 128 (rows66.getD 11 0) 12379400392925869139122192460 12379400392925869139122192396 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip66_12 : secondTest 128 (rows66.getD 12 0) 4835721727601175024369664 18446889209244418048 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip66_13 : secondTest 128 (rows66.getD 13 0) 112026400876506812426917035901548757376 26620905998816830794708076061523968256 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip66_14 : secondTest 128 (rows66.getD 14 0) 138260480749076733217093587621252170883 10654593153715138011769996532290420737 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip66_15 : secondTest 128 (rows66.getD 15 0) 189187085997965824 9007890744475648 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim66 : trimmed high66 kept66 active66 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip66_0
  · exact clip66_1
  · exact clip66_2
  · exact clip66_3
  · exact clip66_4
  · exact clip66_5
  · exact clip66_6
  · exact clip66_7
  · exact clip66_8
  · exact clip66_9
  · exact clip66_10
  · exact clip66_11
  · exact clip66_12
  · exact clip66_13
  · exact clip66_14
  · exact clip66_15

end T17.Maps.Walk
