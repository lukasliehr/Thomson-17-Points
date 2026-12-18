import T17.MapWalkBlocks
/-! Original block 54, with 663 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept54 : List ℕ := [0xfdbfbc93dc980, 0x203800000100000000341a6200803180, 0x200000001d228dfc77eb143c80281b, 0xaa80000000000208d5be3df2dce28000, 0x400000003c9de2104000108007, 0xeeb921ff0baf49c3ef637a3ffd07818, 0x1004403b2802d00d047ffeb021ede, 0xf2285a27fe0504009000200000000000, 0xf7c1b0600000000000001dce78a3083, 0xc00684dc19ca0000781e7e9007f06818, 0xfee064a7f0540fbe7ffddffc0c0fdc01, 0x1e7e0b680660103fb4fe343bc401ff, 0xf6000f60c00600400c000000000, 0x85800000b1e7ed07f0400000000b0000, 0xc7f6020c1e3f082800443b47e3e3ecfc, 0x103b8a000000b7ffa78381e05c02d]
theorem veto54_0 : veto 128 (rows54.getD 0 0) 4463999110203776 = true := by decide +kernel
theorem veto54_1 : veto 128 (rows54.getD 1 0) 42826064489504743289955544499138605440 = true := by decide +kernel
theorem veto54_2 : veto 128 (rows54.getD 2 0) 166153499508336512525399781518878747 = true := by decide +kernel
theorem veto54_3 : veto 128 (rows54.getD 3 0) 226633373281328165937807837995716476928 = true := by decide +kernel
theorem veto54_4 : veto 128 (rows54.getD 4 0) 5070602402031098923885142245383 = true := by decide +kernel
theorem veto54_5 : veto 128 (rows54.getD 5 0) 19832345465122095498656235244540164120 = true := by decide +kernel
theorem veto54_6 : veto 128 (rows54.getD 6 0) 5197685517834916030842647747895006 = true := by decide +kernel
theorem veto54_7 : veto 128 (rows54.getD 7 0) 321882695439668957078071830648224481280 = true := by decide +kernel
theorem veto54_8 : veto 128 (rows54.getD 8 0) 20582812847660330400182361634365911171 = true := by decide +kernel
theorem veto54_9 : veto 128 (rows54.getD 9 0) 255245623688099819991703646670976739352 = true := by decide +kernel
theorem veto54_10 : veto 128 (rows54.getD 10 0) 338789026972121964631116433615588678657 = true := by decide +kernel
theorem veto54_11 : veto 128 (rows54.getD 11 0) 158325393070040819495454780732735999 = true := by decide +kernel
theorem veto54_12 : veto 128 (rows54.getD 12 0) 311842345108571374417153890451456 = true := by decide +kernel
theorem veto54_13 : veto 128 (rows54.getD 13 0) 177451937492345496982662784640564789248 = true := by decide +kernel
theorem veto54_14 : veto 128 (rows54.getD 14 0) 265793717713315734917085911193468792060 = true := by decide +kernel
theorem veto54_15 : veto 128 (rows54.getD 15 0) 5267771586850190829130726351683629 = true := by decide +kernel

theorem served54 : Served high54 kept54 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto54_0
  · exact veto54_1
  · exact veto54_2
  · exact veto54_3
  · exact veto54_4
  · exact veto54_5
  · exact veto54_6
  · exact veto54_7
  · exact veto54_8
  · exact veto54_9
  · exact veto54_10
  · exact veto54_11
  · exact veto54_12
  · exact veto54_13
  · exact veto54_14
  · exact veto54_15

end T17.Maps.Walk
