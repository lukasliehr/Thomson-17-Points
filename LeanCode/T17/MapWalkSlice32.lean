import T17.MapWalkBlocks
/-! Original block 32, with 506 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept32 : List ℕ := [0x5e0000000000003323cfd0f18187cc, 0x1f800000a0400020b0d17e13e2d70700, 0xe0004000000000000000000000001, 0x4000000000000000fb003e00000c0006, 0xb202c00000000000030000c000, 0x2c00000, 0x6e62f00cc064000000000, 0x9f9c77678000000b8980b81401b31200, 0x20c82002c000000002cc3f1008980010, 0xae63200000000000022000004044e86, 0x72dfc2801394fee1ffce0000000b9088, 0x9f83e3631dff07f07cc1b0d99b78fe4, 0x7d02, 0x93ff03ff10e29fe62b8273b73fb8ffde, 0x7f00102fe17f5e20eff80fe17cc63c4d, 0x1802e02e00800000000000000000800]
theorem veto32_0 : veto 128 (rows32.getD 0 0) 488075904702273800766884071377831884 = true := by decide +kernel
theorem veto32_1 : veto 128 (rows32.getD 1 0) 41870681916819823423377383465365735168 = true := by decide +kernel
theorem veto32_2 : veto 128 (rows32.getD 2 0) 72692472932137643856777322784882689 = true := by decide +kernel
theorem veto32_3 : veto 128 (rows32.getD 3 0) 85070591730234615883930176131183673350 = true := by decide +kernel
theorem veto32_4 : veto 128 (rows32.getD 4 0) 14103464011316060790602701258752 = true := by decide +kernel
theorem veto32_5 : veto 128 (rows32.getD 5 0) 46137344 = true := by decide +kernel
theorem veto32_6 : veto 128 (rows32.getD 6 0) 8340566263147024992960512 = true := by decide +kernel
theorem veto32_7 : veto 128 (rows32.getD 7 0) 212159671446590711889717777053722546688 = true := by decide +kernel
theorem veto32_8 : veto 128 (rows32.getD 8 0) 43574404491809037226510025310523097104 = true := by decide +kernel
theorem veto32_9 : veto 128 (rows32.getD 9 0) 14487522355792351667130852270363922054 = true := by decide +kernel
theorem veto32_10 : veto 128 (rows32.getD 10 0) 152693818653661926180039020516786016392 = true := by decide +kernel
theorem veto32_11 : veto 128 (rows32.getD 11 0) 13252003386132573932124551961302765540 = true := by decide +kernel
theorem veto32_12 : veto 128 (rows32.getD 12 0) 32002 = true := by decide +kernel
theorem veto32_13 : veto 128 (rows32.getD 13 0) 196720632134944998949083808661977497566 = true := by decide +kernel
theorem veto32_14 : veto 128 (rows32.getD 14 0) 168812283776749717754864633412233608269 = true := by decide +kernel
theorem veto32_15 : veto 128 (rows32.getD 15 0) 1994775212309780421262099778816182272 = true := by decide +kernel

theorem served32 : Served high32 kept32 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto32_0
  · exact veto32_1
  · exact veto32_2
  · exact veto32_3
  · exact veto32_4
  · exact veto32_5
  · exact veto32_6
  · exact veto32_7
  · exact veto32_8
  · exact veto32_9
  · exact veto32_10
  · exact veto32_11
  · exact veto32_12
  · exact veto32_13
  · exact veto32_14
  · exact veto32_15

end T17.Maps.Walk
