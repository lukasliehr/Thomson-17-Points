import T17.MapWalkBlocks
/-! Original block 68, with 243 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept68 : List ℕ := [0x1818006002a87e7e07bff14f400000f7, 0x40000cdde290806c4000001f000404, 0x800004000000011c107fbe200a0214, 0x7dc684089b210, 0x600000000000000000000000000000, 0x9890040001b3c0100804000002000001, 0x1c00000000000000000000000400001, 0x4000000084090000001000000000200, 0x38dc0070000000004000008002000200, 0x400400000001200c06000000000081c0, 0x6012004c02000000000000000, 0xc2018e000000200000030000008000, 0x1000800200020000000000000000, 0x0, 0x39ff1bfc8f0e4b00002, 0x0]
theorem veto68_0 : veto 128 (rows68.getD 0 0) 32026094630169085082515483241845096695 = true := by decide +kernel
theorem veto68_1 : veto 128 (rows68.getD 1 0) 332308018354265934905178488116872196 = true := by decide +kernel
theorem veto68_2 : veto 128 (rows68.getD 2 0) 664614314805108013978254665272918548 = true := by decide +kernel
theorem veto68_3 : veto 128 (rows68.getD 3 0) 2212665154449936 = true := by decide +kernel
theorem veto68_4 : veto 128 (rows68.getD 4 0) 498460498419343452338927647605129216 = true := by decide +kernel
theorem veto68_5 : veto 128 (rows68.getD 5 0) 202790427237101432188191326917500076033 = true := by decide +kernel
theorem veto68_6 : veto 128 (rows68.getD 6 0) 2326148992623602777581662355494797313 = true := by decide +kernel
theorem veto68_7 : veto 128 (rows68.getD 7 0) 5316911985693594843415139761988305408 = true := by decide +kernel
theorem veto68_8 : veto 128 (rows68.getD 8 0) 75579081946387152563107401613266911744 = true := by decide +kernel
theorem veto68_9 : veto 128 (rows68.getD 9 0) 85091360917670115439698114749822697920 = true := by decide +kernel
theorem veto68_10 : veto 128 (rows68.getD 10 0) 475717168155181675403607539712 = true := by decide +kernel
theorem veto68_11 : veto 128 (rows68.getD 11 0) 1007337123364437827437092175601500160 = true := by decide +kernel
theorem veto68_12 : veto 128 (rows68.getD 12 0) 324558170157572391669358561067008 = true := by decide +kernel
theorem veto68_13 : veto 128 (rows68.getD 13 0) 0 = true := by decide +kernel
theorem veto68_14 : veto 128 (rows68.getD 14 0) 17117551619149401161730 = true := by decide +kernel
theorem veto68_15 : veto 128 (rows68.getD 15 0) 0 = true := by decide +kernel

theorem served68 : Served high68 kept68 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto68_0
  · exact veto68_1
  · exact veto68_2
  · exact veto68_3
  · exact veto68_4
  · exact veto68_5
  · exact veto68_6
  · exact veto68_7
  · exact veto68_8
  · exact veto68_9
  · exact veto68_10
  · exact veto68_11
  · exact veto68_12
  · exact veto68_13
  · exact veto68_14
  · exact veto68_15

end T17.Maps.Walk
