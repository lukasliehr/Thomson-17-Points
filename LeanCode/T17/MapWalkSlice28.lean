import T17.MapWalkBlocks
/-! Original block 28, with 438 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept28 : List ℕ := [0x12800310e60d4005038910c0, 0x80000028000000100000000000000000, 0x39f89c0c83e0076025c1480000000000, 0xcf175bef6bc0ebd00d7002c00000d080, 0x900403033305f3cfc0001901a0000011, 0x9e41301adcfdf7fc20510f03f0340001, 0xc1e769300003e3cfbc7fff80, 0x2600e3d18002f7bf8000301e2fcf0000, 0xe4860079f4f850500016000001dbfffe, 0x83fe0079000180000f4f5c01000039, 0x1e0000000800a84c, 0x40000000000000000000000, 0x200400000000000000800, 0x58000000000800040000000000000, 0x200000fd0fc124005a83c00, 0xc0180140000010000000000000000000]
theorem veto28_0 : veto 128 (rows28.getD 0 0) 5725487160519213753395908800 = true := by decide +kernel
theorem veto28_1 : veto 128 (rows28.getD 1 0) 170141186629595732597408712636994945024 = true := by decide +kernel
theorem veto28_2 : veto 128 (rows28.getD 2 0) 77056850428106332339513979335813890048 = true := by decide +kernel
theorem veto28_3 : veto 128 (rows28.getD 3 0) 275271482623376783339993976747323347072 = true := by decide +kernel
theorem veto28_4 : veto 128 (rows28.getD 4 0) 191429661681166255003819741070625865745 = true := by decide +kernel
theorem veto28_5 : veto 128 (rows28.getD 5 0) 210356498313808403834196975355641987073 = true := by decide +kernel
theorem veto28_6 : veto 128 (rows28.getD 6 0) 60010365493776089360336158592 = true := by decide +kernel
theorem veto28_7 : veto 128 (rows28.getD 7 0) 50515284545110466646621671246458191872 = true := by decide +kernel
theorem veto28_8 : veto 128 (rows28.getD 8 0) 303759760480426685415012917792925810686 = true := by decide +kernel
theorem veto28_9 : veto 128 (rows28.getD 9 0) 685342657955083215561964622343831609 = true := by decide +kernel
theorem veto28_10 : veto 128 (rows28.getD 10 0) 2161727821272098892 = true := by decide +kernel
theorem veto28_11 : veto 128 (rows28.getD 11 0) 1237940039285380274899124224 = true := by decide +kernel
theorem veto28_12 : veto 128 (rows28.getD 12 0) 2419032230849975760717824 = true := by decide +kernel
theorem veto28_13 : veto 128 (rows28.getD 13 0) 28557632721943913158173563142799360 = true := by decide +kernel
theorem veto28_14 : veto 128 (rows28.getD 14 0) 618970311402782563295050752 = true := by decide +kernel
theorem veto28_15 : veto 128 (rows28.getD 15 0) 255336415668320763583067443334114967552 = true := by decide +kernel

theorem served28 : Served high28 kept28 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto28_0
  · exact veto28_1
  · exact veto28_2
  · exact veto28_3
  · exact veto28_4
  · exact veto28_5
  · exact veto28_6
  · exact veto28_7
  · exact veto28_8
  · exact veto28_9
  · exact veto28_10
  · exact veto28_11
  · exact veto28_12
  · exact veto28_13
  · exact veto28_14
  · exact veto28_15

end T17.Maps.Walk
