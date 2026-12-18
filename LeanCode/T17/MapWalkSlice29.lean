import T17.MapWalkBlocks
/-! Original block 29, with 532 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept29 : List ℕ := [0xfc01507fe23800000000020007a0f400, 0xa37abc3f780800ee001600000007c417, 0xf70f78f000000000000000002f3efe1f, 0x1ffbfffffbf86c0802003e4000000600, 0x636fe1307b3ec0333f00000b20000000, 0x2000ef7befaf000787cc1800337011a0, 0x1400236fd73f3e179fe0001000c03e04, 0x7f2f158200067ef9fbf07e3c000170, 0x1de00019fef510007dde62000000000, 0x300000001a7fbda8c0003d3ed57ea00, 0x0, 0x40000000000000000000000000000, 0x30006c40000000, 0x1b8000000000000c03e10e8000000, 0x1be9bf864003fe06780, 0x30f01805830001000000000000000000]
theorem veto29_0 : veto 128 (rows29.getD 0 0) 334972279959413578310115106811895936000 = true := by decide +kernel
theorem veto29_1 : veto 128 (rows29.getD 1 0) 217301441651210138142143849127104463895 = true := by decide +kernel
theorem veto29_2 : veto 128 (rows29.getD 2 0) 328399652315663684645560197455678471711 = true := by decide +kernel
theorem veto29_3 : veto 128 (rows29.getD 3 0) 42514526676436067339863692779391550976 = true := by decide +kernel
theorem veto29_4 : veto 128 (rows29.getD 4 0) 132174483917259176843307214347165499392 = true := by decide +kernel
theorem veto29_5 : veto 128 (rows29.getD 5 0) 42540153180255049441313135854208684448 = true := by decide +kernel
theorem veto29_6 : veto 128 (rows29.getD 6 0) 26585278660976217010624623185483546116 = true := by decide +kernel
theorem veto29_7 : veto 128 (rows29.getD 7 0) 660376678309789490161153018102284656 = true := by decide +kernel
theorem veto29_8 : veto 128 (rows29.getD 8 0) 2481918027105242465435651733400322048 = true := by decide +kernel
theorem veto29_9 : veto 128 (rows29.getD 9 0) 3987683987867312585873885045437491712 = true := by decide +kernel
theorem veto29_10 : veto 128 (rows29.getD 10 0) 0 = true := by decide +kernel
theorem veto29_11 : veto 128 (rows29.getD 11 0) 20769187434139310514121985316880384 = true := by decide +kernel
theorem veto29_12 : veto 128 (rows29.getD 12 0) 13511263812321280 = true := by decide +kernel
theorem veto29_13 : veto 128 (rows29.getD 13 0) 8924260225606735040648228427005952 = true := by decide +kernel
theorem veto29_14 : veto 128 (rows29.getD 14 0) 8238486699696797542272 = true := by decide +kernel
theorem veto29_15 : veto 128 (rows29.getD 15 0) 65049582258238161750604607586811510784 = true := by decide +kernel

theorem served29 : Served high29 kept29 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto29_0
  · exact veto29_1
  · exact veto29_2
  · exact veto29_3
  · exact veto29_4
  · exact veto29_5
  · exact veto29_6
  · exact veto29_7
  · exact veto29_8
  · exact veto29_9
  · exact veto29_10
  · exact veto29_11
  · exact veto29_12
  · exact veto29_13
  · exact veto29_14
  · exact veto29_15

end T17.Maps.Walk
