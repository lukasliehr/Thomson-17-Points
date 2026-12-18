import T17.MapWalkBlocks
/-! Original block 56, with 527 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept56 : List ℕ := [0x242007080000500000007210101a602, 0x16e5900000ec040800042000000, 0xa002c95a0064660a2d0000680820108, 0x63d800001ec000000000000000000000, 0x20100000000001dd81fec2fdf000d, 0xe4bf6cc712cff7b800bd98009000, 0x2000000000000300000d340000000000, 0xffd83bc018401c97fd7f6c3fa0000700, 0xfbd644b2f78a960000fabf9fddfdffb8, 0x4389455e6df87cb004d19a99b8bcbfe, 0x4000761000000008afd4d6ecc032, 0x5080c289a00004048200e000000000, 0x2f0000001b8080000000000000000, 0x80b3302f810000000000000000000000, 0x603ff2f56d877000a000460fb979b0b6, 0x71898800000000001a00900000000000]
theorem veto56_0 : veto 128 (rows56.getD 0 0) 3001156497401436835861028338541897218 = true := by decide +kernel
theorem veto56_1 : veto 128 (rows56.getD 1 0) 29025051646366954900577912356864 = true := by decide +kernel
theorem veto56_2 : veto 128 (rows56.getD 2 0) 13293184238393121502529033499429699848 = true := by decide +kernel
theorem veto56_3 : veto 128 (rows56.getD 3 0) 132715107713666858237245847038152671232 = true := by decide +kernel
theorem veto56_4 : veto 128 (rows56.getD 4 0) 10404876126673309077988861255024653 = true := by decide +kernel
theorem veto56_5 : veto 128 (rows56.getD 5 0) 4639555633718943076451817103593472 = true := by decide +kernel
theorem veto56_6 : veto 128 (rows56.getD 6 0) 42535295865117322100024990887208550400 = true := by decide +kernel
theorem veto56_7 : veto 128 (rows56.getD 7 0) 340075886928076035063695149457809082112 = true := by decide +kernel
theorem veto56_8 : veto 128 (rows56.getD 8 0) 334748771852816650608024079094165405624 = true := by decide +kernel
theorem veto56_9 : veto 128 (rows56.getD 9 0) 5610689209684551979373739947242277886 = true := by decide +kernel
theorem veto56_10 : veto 128 (rows56.getD 10 0) 1298110753207678942129928889221170 = true := by decide +kernel
theorem veto56_11 : veto 128 (rows56.getD 11 0) 417995309968455942152612565311553536 = true := by decide +kernel
theorem veto56_12 : veto 128 (rows56.getD 12 0) 15252372024024044985223566537523200 = true := by decide +kernel
theorem veto56_13 : veto 128 (rows56.getD 13 0) 171071581917455145594751992788938653696 = true := by decide +kernel
theorem veto56_14 : veto 128 (rows56.getD 14 0) 127937930085361117611118165618002079926 = true := by decide +kernel
theorem veto56_15 : veto 128 (rows56.getD 15 0) 150916866601020861652290188409617514496 = true := by decide +kernel

theorem served56 : Served high56 kept56 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto56_0
  · exact veto56_1
  · exact veto56_2
  · exact veto56_3
  · exact veto56_4
  · exact veto56_5
  · exact veto56_6
  · exact veto56_7
  · exact veto56_8
  · exact veto56_9
  · exact veto56_10
  · exact veto56_11
  · exact veto56_12
  · exact veto56_13
  · exact veto56_14
  · exact veto56_15

end T17.Maps.Walk
