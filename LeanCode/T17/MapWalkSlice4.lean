import T17.MapWalkBlocks
/-! Original block 4, with 29 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept4 : List ℕ := [0x0, 0x0, 0x0, 0x0, 0x10000000000000000000000000, 0x0, 0x2004000200020002020000000000, 0x0, 0x0, 0x380000000008100007600, 0x2400200000000, 0x0, 0x400000000000000000000, 0x18000000000000000c8000000000000, 0x0, 0x980000000000000000000000000]
theorem veto4_0 : veto 128 (rows4.getD 0 0) 0 = true := by decide +kernel
theorem veto4_1 : veto 128 (rows4.getD 1 0) 0 = true := by decide +kernel
theorem veto4_2 : veto 128 (rows4.getD 2 0) 0 = true := by decide +kernel
theorem veto4_3 : veto 128 (rows4.getD 3 0) 0 = true := by decide +kernel
theorem veto4_4 : veto 128 (rows4.getD 4 0) 1267650600228229401496703205376 = true := by decide +kernel
theorem veto4_5 : veto 128 (rows4.getD 5 0) 0 = true := by decide +kernel
theorem veto4_6 : veto 128 (rows4.getD 6 0) 649354022384799044199240962146304 = true := by decide +kernel
theorem veto4_7 : veto 128 (rows4.getD 7 0) 0 = true := by decide +kernel
theorem veto4_8 : veto 128 (rows4.getD 8 0) 0 = true := by decide +kernel
theorem veto4_9 : veto 128 (rows4.getD 9 0) 4231240368651756162283008 = true := by decide +kernel
theorem veto4_10 : veto 128 (rows4.getD 10 0) 633327287533568 = true := by decide +kernel
theorem veto4_11 : veto 128 (rows4.getD 11 0) 0 = true := by decide +kernel
theorem veto4_12 : veto 128 (rows4.getD 12 0) 4835703278458516698824704 = true := by decide +kernel
theorem veto4_13 : veto 128 (rows4.getD 13 0) 1993841993677373809412005585762648064 = true := by decide +kernel
theorem veto4_14 : veto 128 (rows4.getD 14 0) 0 = true := by decide +kernel
theorem veto4_15 : veto 128 (rows4.getD 15 0) 192682891234690869027498887217152 = true := by decide +kernel

theorem served4 : Served high4 kept4 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto4_0
  · exact veto4_1
  · exact veto4_2
  · exact veto4_3
  · exact veto4_4
  · exact veto4_5
  · exact veto4_6
  · exact veto4_7
  · exact veto4_8
  · exact veto4_9
  · exact veto4_10
  · exact veto4_11
  · exact veto4_12
  · exact veto4_13
  · exact veto4_14
  · exact veto4_15

end T17.Maps.Walk
