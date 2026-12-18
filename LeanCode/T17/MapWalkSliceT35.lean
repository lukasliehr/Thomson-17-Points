import T17.MapWalkDash
import T17.MapWalkSlice35

/-! Original block 35, with 433 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active35 : List ℕ := [0x2098000135af2a0e47ee30081c043e1c, 0x8470a004000003052d3a663e, 0xa4a3e080a081fa902c0000d6c6c80380, 0x10006601d0400, 0x161d08180007d313408001c4ce410000, 0x102030000000000000, 0x40000000000000000000000000000000, 0x1c082000000000020c186330218fe, 0xc044900000000000000012400000000, 0x824fcf22cf1f8f1cb3f8ffd980250008, 0x2f043, 0x467cdd7eb99fc7fc604e0c5002000000, 0x4000000000000000003d527e380467ce, 0x50020b80800f81700000000000, 0xcad637fecfc83f526c0030247c500200, 0x4c0200000402000000000000000008c]
theorem clip35_0 : secondTest 128 (rows35.getD 0 0) 44986060078188375229646237127466565148 43324525083457230388516478302114037276 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip35_1 : secondTest 128 (rows35.getD 1 0) 170473501909259039394616495249664140862 40988176640638626298079110718 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip35_2 : secondTest 128 (rows35.getD 2 0) 218844309432821932717455785058070168448 218844289147298136112952902190660846464 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip35_3 : secondTest 128 (rows35.getD 3 0) 281502434526208 281502359028736 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip35_4 : secondTest 128 (rows35.getD 4 0) 30401148467724420099012658180372627456 29393756676927848016019675602856509440 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip35_5 : secondTest 128 (rows35.getD 5 0) 75861095879397676679296 297467258987448631296 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip35_6 : secondTest 128 (rows35.getD 6 0) 85070591730234615865843651857942052864 85070591730234615865843651857942052864 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip35_7 : secondTest 128 (rows35.getD 7 0) 9096918198765945553457502667021054 9096819163562802723035510669973758 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip35_8 : secondTest 128 (rows35.getD 8 0) 15972998112347548582537420713601531904 15972985752754196357300756112155344896 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip35_9 : secondTest 128 (rows35.getD 9 0) 183847856403857067745788265248696238840 173214032120510345802224825898178510856 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip35_10 : secondTest 128 (rows35.getD 10 0) 455499 192579 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip35_11 : secondTest 128 (rows35.getD 11 0) 93694296968159927399154865955892363264 93694296968121203974391163894181658624 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip35_12 : secondTest 128 (rows35.getD 12 0) 85070591730234615865860948821835933646 85070591730234615865860912533580572622 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip35_13 : secondTest 128 (rows35.getD 13 0) 127938204149681078823360521426222186496 6338885876170015804619164221440 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip35_14 : secondTest 128 (rows35.getD 14 0) 269616342397066420739295250063152906752 269616342397066420130534681232228221440 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip35_15 : secondTest 128 (rows35.getD 15 0) 17010643969359342371391137738093756556 6314482017163189617929437944200822924 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim35 : trimmed high35 kept35 active35 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip35_0
  · exact clip35_1
  · exact clip35_2
  · exact clip35_3
  · exact clip35_4
  · exact clip35_5
  · exact clip35_6
  · exact clip35_7
  · exact clip35_8
  · exact clip35_9
  · exact clip35_10
  · exact clip35_11
  · exact clip35_12
  · exact clip35_13
  · exact clip35_14
  · exact clip35_15

end T17.Maps.Walk
