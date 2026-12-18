import T17.MapWalkDash
import T17.MapWalkSlice32

/-! Original block 32, with 382 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active32 : List ℕ := [0x5c0000000000003323cfc0e18187c4, 0x1f80000020000000b0817e13e2d60700, 0xa0004000000000000000000000000, 0xb2003c0000000006, 0xb2000000000000000000008000, 0x2c00000, 0x446230008044000000000, 0xc1000000000000b8180901001b21000, 0x2c83c0008800000, 0xa662200000000000002000000000000, 0x70dfc0801300fe61ffce000000090088, 0x9f83e30315bf07e078c090d89b78fe4, 0x7d02, 0x93f703ff10609fe0038273b33fb87dde, 0x7f00102fc07f5a20eff80fe078c61c0d, 0x1802e00c00000000000000000000800]
theorem clip32_0 : secondTest 128 (rows32.getD 0 0) 488075904702273800766884071377831884 477691310985204145509823009731479492 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip32_1 : secondTest 128 (rows32.getD 1 0) 41870681916819823423377383465365735168 41870681877128370323471550044569995008 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip32_2 : secondTest 128 (rows32.getD 2 0) 72692472932137643856777322784882689 51923285497998333342655337468002304 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip32_3 : secondTest 128 (rows32.getD 3 0) 85070591730234615883930176131183673350 12826317709448839174 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip32_4 : secondTest 128 (rows32.getD 4 0) 14103464011316060790602701258752 14102612927539052091650823192576 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip32_5 : secondTest 128 (rows32.getD 5 0) 46137344 46137344 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip32_6 : secondTest 128 (rows32.getD 6 0) 8340566263147024992960512 5166914570558444436193280 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip32_7 : secondTest 128 (rows32.getD 7 0) 212159671446590711889717777053722546688 16033812699155547929147974301770715136 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip32_8 : secondTest 128 (rows32.getD 8 0) 43574404491809037226510025310523097104 200476154258259968 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip32_9 : secondTest 128 (rows32.getD 9 0) 14487522355792351667130852270363922054 13822583839346235303943158384881041408 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip32_10 : secondTest 128 (rows32.getD 10 0) 152693818653661926180039020516786016392 150035322097093963748404351949043466376 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip32_11 : secondTest 128 (rows32.getD 11 0) 13252003386132573932124551961302765540 13252002910604020619884617085281079268 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip32_12 : secondTest 128 (rows32.getD 12 0) 32002 32002 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip32_13 : secondTest 128 (rows32.getD 13 0) 196720632134944998949083808661977497566 196679093759919559857942894677677604318 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip32_14 : secondTest 128 (rows32.getD 14 0) 168812283776749717754864633412233608269 168812283766536693541294314661372894221 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip32_15 : secondTest 128 (rows32.getD 15 0) 1994775212309780421262099778816182272 1994775043940263671893465359137638400 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim32 : trimmed high32 kept32 active32 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip32_0
  · exact clip32_1
  · exact clip32_2
  · exact clip32_3
  · exact clip32_4
  · exact clip32_5
  · exact clip32_6
  · exact clip32_7
  · exact clip32_8
  · exact clip32_9
  · exact clip32_10
  · exact clip32_11
  · exact clip32_12
  · exact clip32_13
  · exact clip32_14
  · exact clip32_15

end T17.Maps.Walk
