import T17.MapWalkBlocks
/-! Original block 67, with 258 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept67 : List ℕ := [0x600800002060000009000000000000, 0x5098018082408042000001000, 0x7e7d8834221000000a400ec002009, 0x1a0200161000000019105, 0x20207f01800001400000001000000, 0x20000000008080000000000800000, 0x2004800000000, 0x5820ce100200003700e1c242, 0x105f8000000000041a0500400000000, 0x17e00006003020080ff7d0000708, 0x78801058000000000800000000000002, 0x11c0182080011000040384800400001, 0x80008b00003140000404880, 0x1600600000500001000000000000000, 0x282080000400000000000000408000, 0x84800c00000300fda24021cfcf0bce28]
theorem veto67_0 : veto 128 (rows67.getD 0 0) 498622757735311639114876119936925696 = true := by decide +kernel
theorem veto67_1 : veto 128 (rows67.getD 1 0) 399081033651590337302431272960 = true := by decide +kernel
theorem veto67_2 : veto 128 (rows67.getD 2 0) 41048468533771639149450045480247305 = true := by decide +kernel
theorem veto67_3 : veto 128 (rows67.getD 3 0) 1965094852044797893513477 = true := by decide +kernel
theorem veto67_4 : veto 128 (rows67.getD 4 0) 10425787438831136682991516884402176 = true := by decide +kernel
theorem veto67_5 : veto 128 (rows67.getD 5 0) 10384593717107581762876539504951296 = true := by decide +kernel
theorem veto67_6 : veto 128 (rows67.getD 6 0) 563259191066624 = true := by decide +kernel
theorem veto67_7 : veto 128 (rows67.getD 7 0) 27274339593293525931952030274 = true := by decide +kernel
theorem veto67_8 : veto 128 (rows67.getD 8 0) 1360219517659295630040466047094489088 = true := by decide +kernel
theorem veto67_9 : veto 128 (rows67.getD 9 0) 484242536541626300887419779548936 = true := by decide +kernel
theorem veto67_10 : veto 128 (rows67.getD 10 0) 160172304982714322367473702903973150722 = true := by decide +kernel
theorem veto67_11 : veto 128 (rows67.getD 11 0) 1474642892370581911356017679632695297 = true := by decide +kernel
theorem veto67_12 : veto 128 (rows67.getD 12 0) 2475921104130446895007942784 = true := by decide +kernel
theorem veto67_13 : veto 128 (rows67.getD 13 0) 1827810188667925865516273041873567744 = true := by decide +kernel
theorem veto67_14 : veto 128 (rows67.getD 14 0) 208351052658347487708456655538651136 = true := by decide +kernel
theorem veto67_15 : veto 128 (rows67.getD 15 0) 176122952830420228435975999199271177768 = true := by decide +kernel

theorem served67 : Served high67 kept67 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto67_0
  · exact veto67_1
  · exact veto67_2
  · exact veto67_3
  · exact veto67_4
  · exact veto67_5
  · exact veto67_6
  · exact veto67_7
  · exact veto67_8
  · exact veto67_9
  · exact veto67_10
  · exact veto67_11
  · exact veto67_12
  · exact veto67_13
  · exact veto67_14
  · exact veto67_15

end T17.Maps.Walk
