import T17.MapWalkBlocks
/-! Original block 45, with 498 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept45 : List ℕ := [0xb3000037670a0403dc2f1c080005, 0x5fe014000000d000000000000000000, 0x80bf8c2088809c45381407cf39e703c7, 0x94d7347f1f902283fc03f70016d00a0f, 0x301ef64c7ba001802000020d10fc7abe, 0x442020000008fc1fdb0270387ef05800, 0x4086121008000001dd815660010003b2, 0xf2e5b303f3a0010061800000000a0500, 0x1bdd00c600180f6ab100811bb82c0030, 0xc00000000397bf15c73ef9cd187e7e77, 0xf02802080018000004600a05800102d8, 0x21f243b6f3463f773b40, 0xb18800088400000000, 0x0, 0x0, 0x6310000000000000000000]
theorem veto45_0 : veto 128 (rows45.getD 0 0) 3630551386031157589184369115267077 = true := by decide +kernel
theorem veto45_1 : veto 128 (rows45.getD 1 0) 7965008734004491537518088608475512832 = true := by decide +kernel
theorem veto45_2 : veto 128 (rows45.getD 2 0) 171135754275340537305705918107165852615 = true := by decide +kernel
theorem veto45_3 : veto 128 (rows45.getD 3 0) 197843151957796849945960145927179078159 = true := by decide +kernel
theorem veto45_4 : veto 128 (rows45.getD 4 0) 63963708235794947548271955606415112894 = true := by decide +kernel
theorem veto45_5 : veto 128 (rows45.getD 5 0) 90554306249965572725566388194837026816 = true := by decide +kernel
theorem veto45_6 : veto 128 (rows45.getD 6 0) 85766725862777628839342409061503075250 = true := by decide +kernel
theorem veto45_7 : veto 128 (rows45.getD 7 0) 322865841824955948208570982242265466112 = true := by decide +kernel
theorem veto45_8 : veto 128 (rows45.getD 8 0) 37036669179134190321924075896879972400 = true := by decide +kernel
theorem veto45_9 : veto 128 (rows45.getD 9 0) 255211775191815752799493840756895809143 = true := by decide +kernel
theorem veto45_10 : veto 128 (rows45.getD 10 0) 319222452061394724239496477056153223896 = true := by decide +kernel
theorem veto45_11 : veto 128 (rows45.getD 11 0) 160307085355265344092992 = true := by decide +kernel
theorem veto45_12 : veto 128 (rows45.getD 12 0) 3274873543198777540608 = true := by decide +kernel
theorem veto45_13 : veto 128 (rows45.getD 13 0) 0 = true := by decide +kernel
theorem veto45_14 : veto 128 (rows45.getD 14 0) 0 = true := by decide +kernel
theorem veto45_15 : veto 128 (rows45.getD 15 0) 119759214005574202619330560 = true := by decide +kernel

theorem served45 : Served high45 kept45 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto45_0
  · exact veto45_1
  · exact veto45_2
  · exact veto45_3
  · exact veto45_4
  · exact veto45_5
  · exact veto45_6
  · exact veto45_7
  · exact veto45_8
  · exact veto45_9
  · exact veto45_10
  · exact veto45_11
  · exact veto45_12
  · exact veto45_13
  · exact veto45_14
  · exact veto45_15

end T17.Maps.Walk
