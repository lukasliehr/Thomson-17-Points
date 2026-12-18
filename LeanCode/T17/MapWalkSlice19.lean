import T17.MapWalkBlocks
/-! Original block 19, with 307 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept19 : List ℕ := [0x0, 0x8c200200000000000000000000000000, 0x40000000000000000000000000000000, 0xc600208c600200000000000000000000, 0x18000000000029000000000008, 0x800000, 0xcc1e16c8000000000008004000800000, 0x2308008005fa1c091e06, 0x1c000008000000000000000000000000, 0x89c9dc607fc00dde2cffe840f3b80ff7, 0x3fb7fbee0239fd80fb51fdcdfc05db01, 0x1ffed240a7fe3f100b02d9f700f90, 0x811000410400c1800000000000000000, 0x60000080007, 0x1001c00180000000000000000060006, 0xc01c000000001801c00000000000000]
theorem veto19_0 : veto 128 (rows19.getD 0 0) 0 = true := by decide +kernel
theorem veto19_1 : veto 128 (rows19.getD 1 0) 186258113474180543993986812216285855744 = true := by decide +kernel
theorem veto19_2 : veto 128 (rows19.getD 2 0) 85070591730234615865843651857942052864 = true := by decide +kernel
theorem veto19_3 : veto 128 (rows19.getD 3 0) 263187803324176390479902983199630819328 = true := by decide +kernel
theorem veto19_4 : veto 128 (rows19.getD 4 0) 1901475900342355642719099944968 = true := by decide +kernel
theorem veto19_5 : veto 128 (rows19.getD 5 0) 8388608 = true := by decide +kernel
theorem veto19_6 : veto 128 (rows19.getD 6 0) 271318742104522666090851652810085236736 = true := by decide +kernel
theorem veto19_7 : veto 128 (rows19.getD 7 0) 165430436888396048178694 = true := by decide +kernel
theorem veto19_8 : veto 128 (rows19.getD 8 0) 37218384515802944555421298436201250816 = true := by decide +kernel
theorem veto19_9 : veto 128 (rows19.getD 9 0) 183152356866652155171886734216976142327 = true := by decide +kernel
theorem veto19_10 : veto 128 (rows19.getD 10 0) 84696663801363844342523349742683282177 = true := by decide +kernel
theorem veto19_11 : veto 128 (rows19.getD 11 0) 10383099536135441319518531308490640 = true := by decide +kernel
theorem veto19_12 : veto 128 (rows19.getD 12 0) 171553493357060122091029357849036718080 = true := by decide +kernel
theorem veto19_13 : veto 128 (rows19.getD 13 0) 6597070290951 = true := by decide +kernel
theorem veto19_14 : veto 128 (rows19.getD 14 0) 1329795910681458355387959232711491590 = true := by decide +kernel
theorem veto19_15 : veto 128 (rows19.getD 15 0) 15959822468921433508762950029470072832 = true := by decide +kernel

theorem served19 : Served high19 kept19 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto19_0
  · exact veto19_1
  · exact veto19_2
  · exact veto19_3
  · exact veto19_4
  · exact veto19_5
  · exact veto19_6
  · exact veto19_7
  · exact veto19_8
  · exact veto19_9
  · exact veto19_10
  · exact veto19_11
  · exact veto19_12
  · exact veto19_13
  · exact veto19_14
  · exact veto19_15

end T17.Maps.Walk
