import T17.MapWalkBlocks
/-! Original block 62, with 493 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept62 : List ℕ := [0xc1ca80c0c80001c13793000b00000200, 0xb6eebfd102a1a19040310baa76188e8, 0x303355080300004000e2, 0x7028006900820c061000206000002801, 0x3180c660030e501de801f71c001833, 0x1980000000008034000000, 0x159a16f27ff023b0230300d00000002, 0x2008129f341b818a1468b6000000000, 0xa8501056fdf1df50802000000077f9d6, 0x5f9bc650000c8194c8000a000080b22d, 0xfd02efc6fe96bf6d83178ea0f7e7f828, 0x381874ffc7ff2, 0x20000000000000000400000000, 0x10000000000000000001000000200, 0x220124a9e1400400000000400200, 0xdf5e00e00060c010000006b086800100]
theorem veto62_0 : veto 128 (rows62.getD 0 0) 257592458574046279054826653482664067584 = true := by decide +kernel
theorem veto62_1 : veto 128 (rows62.getD 1 0) 15197447024057538177058856203358144744 = true := by decide +kernel
theorem veto62_2 : veto 128 (rows62.getD 2 0) 227620502276093734027490 = true := by decide +kernel
theorem veto62_3 : veto 128 (rows62.getD 3 0) 149081235721366252004904175698689665025 = true := by decide +kernel
theorem veto62_4 : veto 128 (rows62.getD 4 0) 257034411387907103284334229433882675 = true := by decide +kernel
theorem veto62_5 : veto 128 (rows62.getD 5 0) 30827608400173594583236608 = true := by decide +kernel
theorem veto62_6 : veto 128 (rows62.getD 6 0) 1794616690844944534405482651737653250 = true := by decide +kernel
theorem veto62_7 : veto 128 (rows62.getD 7 0) 2661075746047672830767782164414070784 = true := by decide +kernel
theorem veto62_8 : veto 128 (rows62.getD 8 0) 223726018451316400691606855116473760214 = true := by decide +kernel
theorem veto62_9 : veto 128 (rows62.getD 9 0) 127085487868009549419816165142985486893 = true := by decide +kernel
theorem veto62_10 : veto 128 (rows62.getD 10 0) 336309930789163671433193763692660389928 = true := by decide +kernel
theorem veto62_11 : veto 128 (rows62.getD 11 0) 986843092647922 = true := by decide +kernel
theorem veto62_12 : veto 128 (rows62.getD 12 0) 2535301200456458803010586279936 = true := by decide +kernel
theorem veto62_13 : veto 128 (rows62.getD 13 0) 5192296858534827628530565048697344 = true := by decide +kernel
theorem veto62_14 : veto 128 (rows62.getD 14 0) 689692501519201480543368445428224 = true := by decide +kernel
theorem veto62_15 : veto 128 (rows62.getD 15 0) 296905936711963880518038089958554599680 = true := by decide +kernel

theorem served62 : Served high62 kept62 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto62_0
  · exact veto62_1
  · exact veto62_2
  · exact veto62_3
  · exact veto62_4
  · exact veto62_5
  · exact veto62_6
  · exact veto62_7
  · exact veto62_8
  · exact veto62_9
  · exact veto62_10
  · exact veto62_11
  · exact veto62_12
  · exact veto62_13
  · exact veto62_14
  · exact veto62_15

end T17.Maps.Walk
