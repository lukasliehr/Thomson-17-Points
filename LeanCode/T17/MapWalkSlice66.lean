import T17.MapWalkBlocks
/-! Original block 66, with 235 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept66 : List ℕ := [0xa04840001010040000024086d, 0xe000800fce01043c3036400002602000, 0x200000000000000106c050220100040, 0x400490010002034406000000010000, 0x20040000000002001000441c00021e03, 0x1c0c0250d0818260018059390168000, 0x1000000000000281681c80000000040, 0x400000000000011000000000010000, 0x10480020000331682001001d61000000, 0x0, 0x2000000000028000008000000160040, 0x28000000010008000000004c, 0x400010008858000000000, 0x5447800010c3f107e001a00000000180, 0x6804000000096200040c400800000483, 0x2a020a701000200]
theorem veto66_0 : veto 128 (rows66.getD 0 0) 793679143408636759297893861485 = true := by decide +kernel
theorem veto66_1 : veto 128 (rows66.getD 1 0) 297749668456428001606993419873101553664 = true := by decide +kernel
theorem veto66_2 : veto 128 (rows66.getD 2 0) 2658455991569831746990940429338280000 = true := by decide +kernel
theorem veto66_3 : veto 128 (rows66.getD 3 0) 332399537749540143768409297987371008 = true := by decide +kernel
theorem veto66_4 : veto 128 (rows66.getD 4 0) 42556065052551456689321910045235092995 = true := by decide +kernel
theorem veto66_5 : veto 128 (rows66.getD 5 0) 2330046150742607498096579318908354560 = true := by decide +kernel
theorem veto66_6 : veto 128 (rows66.getD 6 0) 1329227995784916612395367251818053696 = true := by decide +kernel
theorem veto66_7 : veto 128 (rows66.getD 7 0) 332306998946228987825617343386550272 = true := by decide +kernel
theorem veto66_8 : veto 128 (rows66.getD 8 0) 21641495841678222106357924469900574720 = true := by decide +kernel
theorem veto66_9 : veto 128 (rows66.getD 9 0) 0 = true := by decide +kernel
theorem veto66_10 : veto 128 (rows66.getD 10 0) 2658455991570020640469180706184364096 = true := by decide +kernel
theorem veto66_11 : veto 128 (rows66.getD 11 0) 12379400392925869139122192460 = true := by decide +kernel
theorem veto66_12 : veto 128 (rows66.getD 12 0) 4835721727601175024369664 = true := by decide +kernel
theorem veto66_13 : veto 128 (rows66.getD 13 0) 112026400876506812426917035901548757376 = true := by decide +kernel
theorem veto66_14 : veto 128 (rows66.getD 14 0) 138260480749076733217093587621252170883 = true := by decide +kernel
theorem veto66_15 : veto 128 (rows66.getD 15 0) 189187085997965824 = true := by decide +kernel

theorem served66 : Served high66 kept66 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto66_0
  · exact veto66_1
  · exact veto66_2
  · exact veto66_3
  · exact veto66_4
  · exact veto66_5
  · exact veto66_6
  · exact veto66_7
  · exact veto66_8
  · exact veto66_9
  · exact veto66_10
  · exact veto66_11
  · exact veto66_12
  · exact veto66_13
  · exact veto66_14
  · exact veto66_15

end T17.Maps.Walk
