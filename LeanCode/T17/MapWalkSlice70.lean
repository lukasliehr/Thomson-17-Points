import T17.MapWalkBlocks
/-! Original block 70, with 110 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept70 : List ℕ := [0x20328000060810000000020001b83, 0x40000000000000000000, 0x1000000004000000000000000000000, 0x20000000000000000000, 0x8000002060000002082600080, 0x30002088000480000002000000000000, 0xc740e000000000000040080018000210, 0x100000980600000000000000000, 0x1000000000000220, 0x10e00100005600440444200022a0, 0xc00081600004000000000000000, 0x340000078000000000840000000, 0x2028001000000000000400000002008, 0x8000000, 0x8000000000000000000000000000000, 0x300000000000000000200]
theorem veto70_0 : veto 128 (rows70.getD 0 0) 10448610072836907654177571179862915 = true := by decide +kernel
theorem veto70_1 : veto 128 (rows70.getD 1 0) 302231454903657293676544 = true := by decide +kernel
theorem veto70_2 : veto 128 (rows70.getD 2 0) 1329227995862287125359143327461539840 = true := by decide +kernel
theorem veto70_3 : veto 128 (rows70.getD 3 0) 151115727451828646838272 = true := by decide +kernel
theorem veto70_4 : veto 128 (rows70.getD 4 0) 633825309669528131069525622912 = true := by decide +kernel
theorem veto70_5 : veto 128 (rows70.getD 5 0) 63803603609818820858975046708714536960 = true := by decide +kernel
theorem veto70_6 : veto 128 (rows70.getD 6 0) 264853221419895705650276544140151882256 = true := by decide +kernel
theorem veto70_7 : veto 128 (rows70.getD 7 0) 20282421090217844194000527949824 = true := by decide +kernel
theorem veto70_8 : veto 128 (rows70.getD 8 0) 1152921504606847520 = true := by decide +kernel
theorem veto70_9 : veto 128 (rows70.getD 9 0) 342265971548218198884506669163168 = true := by decide +kernel
theorem veto70_10 : veto 128 (rows70.getD 10 0) 243391417720271259055777084604416 = true := by decide +kernel
theorem veto70_11 : veto 128 (rows70.getD 11 0) 65917831778551906822221425803264 = true := by decide +kernel
theorem veto70_12 : veto 128 (rows70.getD 12 0) 2671436812944331329143348323671875592 = true := by decide +kernel
theorem veto70_13 : veto 128 (rows70.getD 13 0) 134217728 = true := by decide +kernel
theorem veto70_14 : veto 128 (rows70.getD 14 0) 10633823966279326983230456482242756608 = true := by decide +kernel
theorem veto70_15 : veto 128 (rows70.getD 15 0) 3626777458843887524119040 = true := by decide +kernel

theorem served70 : Served high70 kept70 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto70_0
  · exact veto70_1
  · exact veto70_2
  · exact veto70_3
  · exact veto70_4
  · exact veto70_5
  · exact veto70_6
  · exact veto70_7
  · exact veto70_8
  · exact veto70_9
  · exact veto70_10
  · exact veto70_11
  · exact veto70_12
  · exact veto70_13
  · exact veto70_14
  · exact veto70_15

end T17.Maps.Walk
