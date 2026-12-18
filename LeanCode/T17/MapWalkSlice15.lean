import T17.MapWalkBlocks
/-! Original block 15, with 381 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept15 : List ℕ := [0x40920010000000000000000518900a10, 0x28440000000000070890000000000000, 0x0, 0xe31d80318040000000000000, 0x106560084a40000cac0718ec00000000, 0x1000006111c639006520000000e3150, 0x2000000, 0xa90020ca0014c76008c0000000000000, 0x1c878d828c520c6500285400633b029, 0x18180017100de7d064d77798300, 0x4810000000424200c442000000000240, 0xe6c676077b783e403481bb3fc0688277, 0x380001c0cc5, 0xf947722ed49ee0043f00fc0000c00000, 0x7e0100007e1fe583800058a3f, 0x3400df0000000000000000000]
theorem veto15_0 : veto 128 (rows15.getD 0 0) 85828668339231300927838505840598321680 = true := by decide +kernel
theorem veto15_1 : veto 128 (rows15.getD 1 0) 53522196017777003324636557826517368832 = true := by decide +kernel
theorem veto15_2 : veto 128 (rows15.getD 2 0) 0 = true := by decide +kernel
theorem veto15_3 : veto 128 (rows15.getD 3 0) 70288761454255808208311418880 = true := by decide +kernel
theorem veto15_4 : veto 128 (rows15.getD 4 0) 21794017683397184444409596916793344000 = true := by decide +kernel
theorem veto15_5 : veto 128 (rows15.getD 5 0) 1329228476449456219470285628127457616 = true := by decide +kernel
theorem veto15_6 : veto 128 (rows15.getD 6 0) 33554432 = true := by decide +kernel
theorem veto15_7 : veto 128 (rows15.getD 7 0) 224640196328872047294433472062137827328 = true := by decide +kernel
theorem veto15_8 : veto 128 (rows15.getD 8 0) 2370138382545136233423680304334483497 = true := by decide +kernel
theorem veto15_9 : veto 128 (rows15.getD 9 0) 30542458391818166298388572242688 = true := by decide +kernel
theorem veto15_10 : veto 128 (rows15.getD 10 0) 95787492446330600885554896983463821888 = true := by decide +kernel
theorem veto15_11 : veto 128 (rows15.getD 11 0) 306752907725662936412761319702104932983 = true := by decide +kernel
theorem veto15_12 : veto 128 (rows15.getD 12 0) 3848292535493 = true := by decide +kernel
theorem veto15_13 : veto 128 (rows15.getD 13 0) 331348739932393207311304793114804224000 = true := by decide +kernel
theorem veto15_14 : veto 128 (rows15.getD 14 0) 623941122758357251432080837183 = true := by decide +kernel
theorem veto15_15 : veto 128 (rows15.getD 15 0) 257508377574969976073140305920 = true := by decide +kernel

theorem served15 : Served high15 kept15 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto15_0
  · exact veto15_1
  · exact veto15_2
  · exact veto15_3
  · exact veto15_4
  · exact veto15_5
  · exact veto15_6
  · exact veto15_7
  · exact veto15_8
  · exact veto15_9
  · exact veto15_10
  · exact veto15_11
  · exact veto15_12
  · exact veto15_13
  · exact veto15_14
  · exact veto15_15

end T17.Maps.Walk
