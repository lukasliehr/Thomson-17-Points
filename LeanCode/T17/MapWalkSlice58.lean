import T17.MapWalkBlocks
/-! Original block 58, with 547 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept58 : List ℕ := [0x141e81340101a034056001dddc93d0d, 0xb097d23481202c012002031b0000000, 0xb41d956cb180000824b258000080fdb7, 0xff9fc026c002020a0001917f385ffbf6, 0x40000010000000000000078a00702ac, 0xa128000000000000014450505500e000, 0x660000ff02d10267c00ced90be003c22, 0x4000400000000c4000451ffe27882180, 0x31aa8c000000000001018048, 0x3ff9ffbf8000148038082602380e1800, 0x1f0803dc084b13e1b33a632359c03e7c, 0x21378d000000000000000000000000dc, 0x1b960e021411c01b100000481bb00623, 0x287bf0e896b63a0, 0xc26ae916e00000004ea1c2804000000, 0xf40200001b4c80b00808000091018027]
theorem veto58_0 : veto 128 (rows58.getD 0 0) 1671434335779320910503657653098069261 = true := by decide +kernel
theorem veto58_1 : veto 128 (rows58.getD 1 0) 14670776721851726868348269565810049024 = true := by decide +kernel
theorem veto58_2 : veto 128 (rows58.getD 2 0) 239414646540788452156861258463774309815 = true := by decide +kernel
theorem veto58_3 : veto 128 (rows58.getD 3 0) 339782611418398211212711706095213607926 = true := by decide +kernel
theorem veto58_4 : veto 128 (rows58.getD 4 0) 5316912062367826005879566352746218156 = true := by decide +kernel
theorem veto58_5 : veto 128 (rows58.getD 5 0) 214213399195712848642745442756712259584 = true := by decide +kernel
theorem veto58_6 : veto 128 (rows58.getD 6 0) 135581275774114507048122856429561330722 = true := by decide +kernel
theorem veto58_7 : veto 128 (rows58.getD 7 0) 85071889804449307421759656585016648064 = true := by decide +kernel
theorem veto58_8 : veto 128 (rows58.getD 8 0) 15370944001887997077561114696 = true := by decide +kernel
theorem veto58_9 : veto 128 (rows58.getD 9 0) 85039432838867021542573111781018703872 = true := by decide +kernel
theorem veto58_10 : veto 128 (rows58.getD 10 0) 41247684524191878177648997991475854972 = true := by decide +kernel
theorem veto58_11 : veto 128 (rows58.getD 11 0) 44152960007875754210924586849789804764 = true := by decide +kernel
theorem veto58_12 : veto 128 (rows58.getD 12 0) 36668284533374887993537048372371785251 = true := by decide +kernel
theorem veto58_13 : veto 128 (rows58.getD 13 0) 182324379087758240 = true := by decide +kernel
theorem veto58_14 : veto 128 (rows58.getD 14 0) 16151583891441264964414645508090363904 = true := by decide +kernel
theorem veto58_15 : veto 128 (rows58.getD 15 0) 324342015573685123981368489215927615527 = true := by decide +kernel

theorem served58 : Served high58 kept58 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto58_0
  · exact veto58_1
  · exact veto58_2
  · exact veto58_3
  · exact veto58_4
  · exact veto58_5
  · exact veto58_6
  · exact veto58_7
  · exact veto58_8
  · exact veto58_9
  · exact veto58_10
  · exact veto58_11
  · exact veto58_12
  · exact veto58_13
  · exact veto58_14
  · exact veto58_15

end T17.Maps.Walk
