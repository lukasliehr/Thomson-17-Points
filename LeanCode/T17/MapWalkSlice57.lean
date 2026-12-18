import T17.MapWalkBlocks
/-! Original block 57, with 543 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept57 : List ℕ := [0xe01bef1789997ba3fee816067f700600, 0x5c2a1316145fdd2c192f30badb5d4d01, 0x701d8a0c14861a428e0424fe3fffeadf, 0x100000000008101f3e031f1b843d, 0xb840007e080f20dbf600000000040408, 0x72ca03d0000084080180000000027, 0xd37c930c0100580000000030540088, 0x800e75407031f048000000040000, 0x8000f0c0a80400203e200080000, 0x3de0028504877e5b377c00407f806e80, 0x4100000220000000687dc7868841fd, 0x894000080e5150000c4b200001028, 0x3abecaea0d10020, 0x18000000000000000000000000000000, 0x40000010124900800002eb0610000040, 0x71840cfbf1a45079762c803b80002815]
theorem veto57_0 : veto 128 (rows57.getD 0 0) 297892112431729602325924137905691821568 = true := by decide +kernel
theorem veto57_1 : veto 128 (rows57.getD 1 0) 122507439195378360368856479782221466881 = true := by decide +kernel
theorem veto57_2 : veto 128 (rows57.getD 2 0) 149026912066423162133646601075369700063 = true := by decide +kernel
theorem veto57_3 : veto 128 (rows57.getD 3 0) 324518553658575462451157709587517 = true := by decide +kernel
theorem veto57_4 : veto 128 (rows57.getD 4 0) 244910268208613395518988539734979249160 = true := by decide +kernel
theorem veto57_5 : veto 128 (rows57.getD 5 0) 37251199416892500516125106006655015 = true := by decide +kernel
theorem veto57_6 : veto 128 (rows57.getD 6 0) 1098101306196621700599364376709038216 = true := by decide +kernel
theorem veto57_7 : veto 128 (rows57.getD 7 0) 2597293911189841318330645218590720 = true := by decide +kernel
theorem veto57_8 : veto 128 (rows57.getD 8 0) 162263933661059979266527832047616 = true := by decide +kernel
theorem veto57_9 : veto 128 (rows57.getD 9 0) 82246033342758233062182788033260056192 = true := by decide +kernel
theorem veto57_10 : veto 128 (rows57.getD 10 0) 337499296462419441754252225926414845 = true := by decide +kernel
theorem veto57_11 : veto 128 (rows57.getD 11 0) 44540171645443382468079663624228904 = true := by decide +kernel
theorem veto57_12 : veto 128 (rows57.getD 12 0) 264565237897822240 = true := by decide +kernel
theorem veto57_13 : veto 128 (rows57.getD 13 0) 31901471898837980949691369446728269824 = true := by decide +kernel
theorem veto57_14 : veto 128 (rows57.getD 14 0) 85070593003544200216873195317491662912 = true := by decide +kernel
theorem veto57_15 : veto 128 (rows57.getD 15 0) 150888410058990657016740991899969529877 = true := by decide +kernel

theorem served57 : Served high57 kept57 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto57_0
  · exact veto57_1
  · exact veto57_2
  · exact veto57_3
  · exact veto57_4
  · exact veto57_5
  · exact veto57_6
  · exact veto57_7
  · exact veto57_8
  · exact veto57_9
  · exact veto57_10
  · exact veto57_11
  · exact veto57_12
  · exact veto57_13
  · exact veto57_14
  · exact veto57_15

end T17.Maps.Walk
