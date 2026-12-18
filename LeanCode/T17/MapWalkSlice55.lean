import T17.MapWalkBlocks
/-! Original block 55, with 340 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept55 : List ℕ := [0x2044000120000080100000090008, 0x3000205800000033021200000002, 0x28000000000, 0x66744920200d006800000000000, 0x2000000000000033083400808830, 0x1db5f8024000008640080040, 0xc808000817184c000000000040003030, 0x83540519e15000f850000010000054, 0x4c003002002000004a000000000, 0x62043c0c3f06000000400d6746a8000, 0x16287c00f01c1b00001f60f807c05000, 0x6032869f2501fe5c00c, 0xf807c803000074c4841000000002000, 0x6c01ffc3c48d2e1, 0xc78720000040000000000c060000000, 0x38c0001800600b7e56b01800182]
theorem veto55_0 : veto 128 (rows55.getD 0 0) 654424623727865011635520056918024 = true := by decide +kernel
theorem veto55_1 : veto 128 (rows55.getD 1 0) 973565670881066603836534773776386 = true := by decide +kernel
theorem veto55_2 : veto 128 (rows55.getD 2 0) 2748779069440 = true := by decide +kernel
theorem veto55_3 : veto 128 (rows55.getD 3 0) 129876179854176487291237854871552 = true := by decide +kernel
theorem veto55_4 : veto 128 (rows55.getD 4 0) 649037107316853467930555293141040 = true := by decide +kernel
theorem veto55_5 : veto 128 (rows55.getD 5 0) 9195052046562181288099840064 = true := by decide +kernel
theorem veto55_6 : veto 128 (rows55.getD 6 0) 265887138172824281661318742550027186224 = true := by decide +kernel
theorem veto55_7 : veto 128 (rows55.getD 7 0) 681895015025093093133143729812537428 = true := by decide +kernel
theorem veto55_8 : veto 128 (rows55.getD 8 0) 96342374223527519494016925171712 = true := by decide +kernel
theorem veto55_9 : veto 128 (rows55.getD 9 0) 8142895668073429581260322380677021696 = true := by decide +kernel
theorem veto55_10 : veto 128 (rows55.getD 10 0) 29453222874710774900133440572432076800 = true := by decide +kernel
theorem veto55_11 : veto 128 (rows55.getD 11 0) 28392451254499018129420 = true := by decide +kernel
theorem veto55_12 : veto 128 (rows55.getD 12 0) 20605559109517165598125726499579371520 = true := by decide +kernel
theorem veto55_13 : veto 128 (rows55.getD 13 0) 486423927959638753 = true := by decide +kernel
theorem veto55_14 : veto 128 (rows55.getD 14 0) 16576123767142821783976133612460310528 = true := by decide +kernel
theorem veto55_15 : veto 128 (rows55.getD 15 0) 71939173376451480183492413751682 = true := by decide +kernel

theorem served55 : Served high55 kept55 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto55_0
  · exact veto55_1
  · exact veto55_2
  · exact veto55_3
  · exact veto55_4
  · exact veto55_5
  · exact veto55_6
  · exact veto55_7
  · exact veto55_8
  · exact veto55_9
  · exact veto55_10
  · exact veto55_11
  · exact veto55_12
  · exact veto55_13
  · exact veto55_14
  · exact veto55_15

end T17.Maps.Walk
