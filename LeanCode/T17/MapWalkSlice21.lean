import T17.MapWalkBlocks
/-! Original block 21, with 664 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept21 : List ℕ := [0x67fc7f2f379ff26dcec8ff01fcde701f, 0x3ff380008010d44f9d8319f63f2f3673, 0x3340f0ef8126076307f81fa0fdf007ee, 0xf4104f3e404367d8f2fcfed836ffc1e6, 0x927f02c878838c5f30000001b98c8001, 0x20000090c89f1e41814661f424c26c4, 0x8b037f61f435027683481e83dc0764c0, 0x200000000000000611398b3367c79, 0x80000000010000000000000000000000, 0x5733b8155b0f38000041081001002010, 0xf307cbe405822a00641956fec008472, 0xd131981980004c504000007902000000, 0x80000a029e000040a6f9c72b1d8, 0x10000c1000000004008430000000, 0x147c604858c009012172d1002c3e0080, 0x4070af50040000810300850471]
theorem veto21_0 : veto 128 (rows21.getD 0 0) 138221521981155452987826623539599798303 = true := by decide +kernel
theorem veto21_1 : veto 128 (rows21.getD 1 0) 85005688059137357201070117736550446707 = true := by decide +kernel
theorem veto21_2 : veto 128 (rows21.getD 2 0) 68127821537782196127864700924383463406 = true := by decide +kernel
theorem veto21_3 : veto 128 (rows21.getD 3 0) 324416314963649323661171702985958343142 = true := by decide +kernel
theorem veto21_4 : veto 128 (rows21.getD 4 0) 194726765533380584057125548380859957249 = true := by decide +kernel
theorem veto21_5 : veto 128 (rows21.getD 5 0) 2658456708503879627245141915249419972 = true := by decide +kernel
theorem veto21_6 : veto 128 (rows21.getD 6 0) 184780851931408765558055743863728334016 = true := by decide +kernel
theorem veto21_7 : veto 128 (rows21.getD 7 0) 10384593717069655284385611962023033 = true := by decide +kernel
theorem veto21_8 : veto 128 (rows21.getD 8 0) 170141183460778716741508648784608886784 = true := by decide +kernel
theorem veto21_9 : veto 128 (rows21.getD 9 0) 115911376428412976092173331445862899728 = true := by decide +kernel
theorem veto21_10 : veto 128 (rows21.getD 10 0) 20190180278038729950165728833390543986 = true := by decide +kernel
theorem veto21_11 : veto 128 (rows21.getD 11 0) 278066158611693883538542629064242364416 = true := by decide +kernel
theorem veto21_12 : veto 128 (rows21.getD 12 0) 162259470455093599339786745852376 = true := by decide +kernel
theorem veto21_13 : veto 128 (rows21.getD 13 0) 324522286821357697884515161079808 = true := by decide +kernel
theorem veto21_14 : veto 128 (rows21.getD 14 0) 27230357569373124815206611720827961472 = true := by decide +kernel
theorem veto21_15 : veto 128 (rows21.getD 15 0) 5105476661894446561505910785137 = true := by decide +kernel

theorem served21 : Served high21 kept21 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto21_0
  · exact veto21_1
  · exact veto21_2
  · exact veto21_3
  · exact veto21_4
  · exact veto21_5
  · exact veto21_6
  · exact veto21_7
  · exact veto21_8
  · exact veto21_9
  · exact veto21_10
  · exact veto21_11
  · exact veto21_12
  · exact veto21_13
  · exact veto21_14
  · exact veto21_15

end T17.Maps.Walk
