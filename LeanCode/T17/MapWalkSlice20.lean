import T17.MapWalkBlocks
/-! Original block 20, with 702 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept20 : List ℕ := [0x2a20880262010000000000000, 0x1205a07880000004a4020000002a1, 0x101e02661f85823000000200000, 0x4200407219c300442004064338e00000, 0x40f83b406cc0fe1b413df05fdc7fe784, 0x413e5cc2c2cfb07c1ed877132fb0fa81, 0x1800198410400308200000c18400002c, 0xcee307fc01b9167fb147f703ff8e00c3, 0xe87eddddc1b3fb0fb47e9bfc3ff8189c, 0x800000000000ff920a7ebe4054ecfb81, 0x298c03fc001900cf9b89fdc0bfe3, 0x43eb73130032b201f21010008a001800, 0x3a9901004ff56d240b10e7b00fb, 0xb00d61d73fef000000131f8c6e7f3800, 0x2c6418b3487d0d8a0000c0004760, 0x78ff3918c6002739c319ca30000a31c6]
theorem veto20_0 : veto 128 (rows20.getD 0 0) 208603173192339922078291460096 = true := by decide +kernel
theorem veto20_1 : veto 128 (rows20.getD 1 0) 5848466831286945110384930619130529 = true := by decide +kernel
theorem veto20_2 : veto 128 (rows20.getD 2 0) 20431008810197753701378864185344 = true := by decide +kernel
theorem veto20_3 : veto 128 (rows20.getD 3 0) 87730354836002474981736936480939442176 = true := by decide +kernel
theorem veto20_4 : veto 128 (rows20.getD 4 0) 86359483117577964281113026806646040452 = true := by decide +kernel
theorem veto20_5 : veto 128 (rows20.getD 5 0) 86723623543486927748797925094987987585 = true := by decide +kernel
theorem veto20_6 : veto 128 (rows20.getD 6 0) 31901989422224669850920632881558585388 = true := by decide +kernel
theorem veto20_7 : veto 128 (rows20.getD 7 0) 274999780461477497380190340712275771587 = true := by decide +kernel
theorem veto20_8 : veto 128 (rows20.getD 8 0) 309039624408170383687385363592615827612 = true := by decide +kernel
theorem veto20_9 : veto 128 (rows20.getD 9 0) 170141183460470438629121321207964957569 = true := by decide +kernel
theorem veto20_10 : veto 128 (rows20.getD 10 0) 842671969606512728604871544061923 = true := by decide +kernel
theorem veto20_11 : veto 128 (rows20.getD 11 0) 90280799461845842598484793167982893056 = true := by decide +kernel
theorem veto20_12 : veto 128 (rows20.getD 12 0) 74281373483692713653349929124091 = true := by decide +kernel
theorem veto20_13 : veto 128 (rows20.getD 13 0) 234013611564879130058742662971927771136 = true := by decide +kernel
theorem veto20_14 : veto 128 (rows20.getD 14 0) 900356483192374561081405768484704 = true := by decide +kernel
theorem veto20_15 : veto 128 (rows20.getD 15 0) 160832553253217811463732448780406632902 = true := by decide +kernel

theorem served20 : Served high20 kept20 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto20_0
  · exact veto20_1
  · exact veto20_2
  · exact veto20_3
  · exact veto20_4
  · exact veto20_5
  · exact veto20_6
  · exact veto20_7
  · exact veto20_8
  · exact veto20_9
  · exact veto20_10
  · exact veto20_11
  · exact veto20_12
  · exact veto20_13
  · exact veto20_14
  · exact veto20_15

end T17.Maps.Walk
