import T17.MapWalkBlocks
/-! Original block 59, with 459 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept59 : List ℕ := [0x40000432651a05571000006c1800be, 0x47c1f7b3f617c49270808000020f1002, 0xde315cc4000001000c0000003dcdaaa, 0x1fdfe0e00300541882c058000000010, 0x11000000321658000066e38296e00, 0x1b7200c00000000000000000000, 0x101a800, 0x600b000000000000000000000, 0x3b1d800003e391dbd0000000000000, 0x1b8ee004004300000000604420006180, 0xc2b42c9c3f8381c40000000458424164, 0x37667b3eedd10ec00200812701800200, 0x110341c0002ec53520036ee8cb6009, 0x8100000000000000000001000, 0x78fe9a0686e4c3358586a41660c00000, 0x4900826fc5d08000116d1c000000526]
theorem veto59_0 : veto 128 (rows59.getD 0 0) 332307331455353904167422384194191550 = true := by decide +kernel
theorem veto59_1 : veto 128 (rows59.getD 1 0) 95382325007601486719451751943039291394 = true := by decide +kernel
theorem veto59_2 : veto 128 (rows59.getD 2 0) 18459057445045182738197719198952381098 = true := by decide +kernel
theorem veto59_3 : veto 128 (rows59.getD 3 0) 2648031942285883246934936618195222544 = true := by decide +kernel
theorem veto59_4 : veto 128 (rows59.getD 4 0) 5516815415977742252622790143864320 = true := by decide +kernel
theorem veto59_5 : veto 128 (rows59.getD 5 0) 34791081371186162621315083665408 = true := by decide +kernel
theorem veto59_6 : veto 128 (rows59.getD 6 0) 16885760 = true := by decide +kernel
theorem veto59_7 : veto 128 (rows59.getD 7 0) 475581746029838200296011988992 = true := by decide +kernel
theorem veto59_8 : veto 128 (rows59.getD 8 0) 306943845741563999628311601671569408 = true := by decide +kernel
theorem veto59_9 : veto 128 (rows59.getD 9 0) 36631005616849540152800721665198678400 = true := by decide +kernel
theorem veto59_10 : veto 128 (rows59.getD 10 0) 258805749422082398917161761707072307556 = true := by decide +kernel
theorem veto59_11 : veto 128 (rows59.getD 11 0) 73639653769868932946678693557790835200 = true := by decide +kernel
theorem veto59_12 : veto 128 (rows59.getD 12 0) 88335103075809204271345037478682633 = true := by decide +kernel
theorem veto59_13 : veto 128 (rows59.getD 13 0) 638777060271256221847948103680 = true := by decide +kernel
theorem veto59_14 : veto 128 (rows59.getD 14 0) 160829326904453236660630434957544652800 = true := by decide +kernel
theorem veto59_15 : veto 128 (rows59.getD 15 0) 6064768078818373780745301300353172774 = true := by decide +kernel

theorem served59 : Served high59 kept59 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto59_0
  · exact veto59_1
  · exact veto59_2
  · exact veto59_3
  · exact veto59_4
  · exact veto59_5
  · exact veto59_6
  · exact veto59_7
  · exact veto59_8
  · exact veto59_9
  · exact veto59_10
  · exact veto59_11
  · exact veto59_12
  · exact veto59_13
  · exact veto59_14
  · exact veto59_15

end T17.Maps.Walk
