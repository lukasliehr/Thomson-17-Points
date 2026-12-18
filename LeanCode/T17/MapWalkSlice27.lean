import T17.MapWalkBlocks
/-! Original block 27, with 364 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept27 : List ℕ := [0x10804f676403701f6599a3be7c9560db, 0x6e00630006380000000447802330000, 0x275b05833e9f270c1778b286f980200, 0x408072020001005c86ece033581f8000, 0xc80000400201018300000000000c01, 0x2002402108c0004001a00002010464, 0x621f0000042b0000000000003840008, 0x10600022228b040900000240, 0x1008d2a800008d020000e00000e2c300, 0x600000006e1802012418069d468058, 0x15008060, 0x400000000000000, 0x0, 0x40f4009001800000000000000000000, 0x27475200100e84000003a070001fc0, 0x3c0c003d0001b5022400000000001040]
theorem veto27_0 : veto 128 (rows27.getD 0 0) 21933872432263196597912641615563153627 = true := by decide +kernel
theorem veto27_1 : veto 128 (rows27.getD 1 0) 9138567968551007339976152598151626752 = true := by decide +kernel
theorem veto27_2 : veto 128 (rows27.getD 2 0) 3269531416253510637125767128791122432 = true := by decide +kernel
theorem veto27_3 : veto 128 (rows27.getD 3 0) 85737518081279425753895022178982658048 = true := by decide +kernel
theorem veto27_4 : veto 128 (rows27.getD 4 0) 1038459391516428756164184684902747137 = true := by decide +kernel
theorem veto27_5 : veto 128 (rows27.getD 5 0) 166199145118306130009588452345054308 = true := by decide +kernel
theorem veto27_6 : veto 128 (rows27.getD 6 0) 8151581549426641190661646664002174984 = true := by decide +kernel
theorem veto27_7 : veto 128 (rows27.getD 7 0) 5067817665502911662246593088 = true := by decide +kernel
theorem veto27_8 : veto 128 (rows27.getD 8 0) 21313458923775667725254720631286711040 = true := by decide +kernel
theorem veto27_9 : veto 128 (rows27.getD 9 0) 498460498552438666267830985614065752 = true := by decide +kernel
theorem veto27_10 : veto 128 (rows27.getD 10 0) 352354400 = true := by decide +kernel
theorem veto27_11 : veto 128 (rows27.getD 11 0) 288230376151711744 = true := by decide +kernel
theorem veto27_12 : veto 128 (rows27.getD 12 0) 0 = true := by decide +kernel
theorem veto27_13 : veto 128 (rows27.getD 13 0) 5396095223314796461000107752230486016 = true := by decide +kernel
theorem veto27_14 : veto 128 (rows27.getD 14 0) 203946125293455077003288241382629312 = true := by decide +kernel
theorem veto27_15 : veto 128 (rows27.getD 15 0) 79815992142317347389535958346695184448 = true := by decide +kernel

theorem served27 : Served high27 kept27 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto27_0
  · exact veto27_1
  · exact veto27_2
  · exact veto27_3
  · exact veto27_4
  · exact veto27_5
  · exact veto27_6
  · exact veto27_7
  · exact veto27_8
  · exact veto27_9
  · exact veto27_10
  · exact veto27_11
  · exact veto27_12
  · exact veto27_13
  · exact veto27_14
  · exact veto27_15

end T17.Maps.Walk
