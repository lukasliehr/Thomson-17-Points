import T17.MapWalkBlocks
/-! Original block 17, with 517 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept17 : List ℕ := [0x29805080a73bc608601c00000000, 0x88000000100010a228821444200000, 0x0, 0x40000000000000000000000000000000, 0x6eef99c3ecfef02a06e2288214050081, 0x4000000000000000000000a08e7b9f2a, 0xfefc03dfc1ddc7cfe08c0a20a7033214, 0x32ff60fc0e316e5fbf70fe5cadf72f73, 0x5b08b7707bb800000000017aa89fa7cd, 0x7edc0f01937d3f386a803f0603d, 0x67181800000000012100200805000000, 0x120520900a212100400000004804204c, 0x0, 0xe000501c81222880901c6000000000, 0xdf73f2236e5b9fdd01b616e6f8524290, 0x888000034489647c39810]
theorem veto17_0 : veto 128 (rows17.getD 0 0) 841744912884572771172515586244608 = true := by decide +kernel
theorem veto17_1 : veto 128 (rows17.getD 1 0) 706152372780079677426619003688714240 = true := by decide +kernel
theorem veto17_2 : veto 128 (rows17.getD 2 0) 0 = true := by decide +kernel
theorem veto17_3 : veto 128 (rows17.getD 3 0) 85070591730234615865843651857942052864 = true := by decide +kernel
theorem veto17_4 : veto 128 (rows17.getD 4 0) 147459157217038282428992955212225642625 = true := by decide +kernel
theorem veto17_5 : veto 128 (rows17.getD 5 0) 85070591730234615865843652547527286570 = true := by decide +kernel
theorem veto17_6 : veto 128 (rows17.getD 6 0) 338932448312827183003156097913585873428 = true := by decide +kernel
theorem veto17_7 : veto 128 (rows17.getD 7 0) 67787402569383627574647957874900676467 = true := by decide +kernel
theorem veto17_8 : veto 128 (rows17.getD 8 0) 121005006584096391467402616127673575373 = true := by decide +kernel
theorem veto17_9 : veto 128 (rows17.getD 9 0) 160813653124613752436110440554557 = true := by decide +kernel
theorem veto17_10 : veto 128 (rows17.getD 10 0) 137035585468281658433091713750584524800 = true := by decide +kernel
theorem veto17_11 : veto 128 (rows17.getD 11 0) 23952725857518779250895713517003087948 = true := by decide +kernel
theorem veto17_12 : veto 128 (rows17.getD 12 0) 0 = true := by decide +kernel
theorem veto17_13 : veto 128 (rows17.getD 13 0) 1163080843386495543259903897555173376 = true := by decide +kernel
theorem veto17_14 : veto 128 (rows17.getD 14 0) 297019868349031634801381809128314389136 = true := by decide +kernel
theorem veto17_15 : veto 128 (rows17.getD 15 0) 10313648413303814221961232 = true := by decide +kernel

theorem served17 : Served high17 kept17 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto17_0
  · exact veto17_1
  · exact veto17_2
  · exact veto17_3
  · exact veto17_4
  · exact veto17_5
  · exact veto17_6
  · exact veto17_7
  · exact veto17_8
  · exact veto17_9
  · exact veto17_10
  · exact veto17_11
  · exact veto17_12
  · exact veto17_13
  · exact veto17_14
  · exact veto17_15

end T17.Maps.Walk
