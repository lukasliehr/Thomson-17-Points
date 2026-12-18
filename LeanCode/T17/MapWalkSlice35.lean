import T17.MapWalkBlocks
/-! Original block 35, with 540 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept35 : List ℕ := [0x21d8000135af2a0e47ee30081c243e1c, 0x804000908470a004000003053f3a663e, 0xa4a3e180aa91fa926c0000d6d6c80380, 0x10006649d0400, 0x16df0c580007d313708001c4cec90000, 0x10107031050014000080, 0x40000000000000000000000000000000, 0x1c083400000000020c18637021afe, 0xc04499c000000000000012600000000, 0x8a4fcf26cf9f8f9eb7f8ffd9d03702f8, 0x6f34b, 0x467cdd7eb9bfcffd705e0df17a000000, 0x4000000000000000003d737f3c9667ce, 0x604000789b1b80800f81fc0000200000, 0xcad637fecfc83f736c4030247c500200, 0xccc218000402080000000000000008c]
theorem veto35_0 : veto 128 (rows35.getD 0 0) 44986060078188375229646237127466565148 = true := by decide +kernel
theorem veto35_1 : veto 128 (rows35.getD 1 0) 170473501909259039394616495249664140862 = true := by decide +kernel
theorem veto35_2 : veto 128 (rows35.getD 2 0) 218844309432821932717455785058070168448 = true := by decide +kernel
theorem veto35_3 : veto 128 (rows35.getD 3 0) 281502434526208 = true := by decide +kernel
theorem veto35_4 : veto 128 (rows35.getD 4 0) 30401148467724420099012658180372627456 = true := by decide +kernel
theorem veto35_5 : veto 128 (rows35.getD 5 0) 75861095879397676679296 = true := by decide +kernel
theorem veto35_6 : veto 128 (rows35.getD 6 0) 85070591730234615865843651857942052864 = true := by decide +kernel
theorem veto35_7 : veto 128 (rows35.getD 7 0) 9096918198765945553457502667021054 = true := by decide +kernel
theorem veto35_8 : veto 128 (rows35.getD 8 0) 15972998112347548582537420713601531904 = true := by decide +kernel
theorem veto35_9 : veto 128 (rows35.getD 9 0) 183847856403857067745788265248696238840 = true := by decide +kernel
theorem veto35_10 : veto 128 (rows35.getD 10 0) 455499 = true := by decide +kernel
theorem veto35_11 : veto 128 (rows35.getD 11 0) 93694296968159927399154865955892363264 = true := by decide +kernel
theorem veto35_12 : veto 128 (rows35.getD 12 0) 85070591730234615865860948821835933646 = true := by decide +kernel
theorem veto35_13 : veto 128 (rows35.getD 13 0) 127938204149681078823360521426222186496 = true := by decide +kernel
theorem veto35_14 : veto 128 (rows35.getD 14 0) 269616342397066420739295250063152906752 = true := by decide +kernel
theorem veto35_15 : veto 128 (rows35.getD 15 0) 17010643969359342371391137738093756556 = true := by decide +kernel

theorem served35 : Served high35 kept35 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto35_0
  · exact veto35_1
  · exact veto35_2
  · exact veto35_3
  · exact veto35_4
  · exact veto35_5
  · exact veto35_6
  · exact veto35_7
  · exact veto35_8
  · exact veto35_9
  · exact veto35_10
  · exact veto35_11
  · exact veto35_12
  · exact veto35_13
  · exact veto35_14
  · exact veto35_15

end T17.Maps.Walk
