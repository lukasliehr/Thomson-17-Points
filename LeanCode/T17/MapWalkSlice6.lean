import T17.MapWalkBlocks
/-! Original block 6, with 250 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept6 : List ℕ := [0x100040000000000000000000000, 0x10002000000000000, 0x10000000000000000000, 0x0, 0x20008000000000000000000000000000, 0x10020000400000000000000000000, 0xb0005803a000058003ec000000000000, 0xb0f30a512b41bb00e019ce3ed82c9, 0x5000fc1008432c1e0000a000b35e62d, 0x0, 0x0, 0xb4000f001c0003058000370000000000, 0x8b83d81709ca06fc0fe0022b93fe02c, 0xfc06103087f01f000102c0c295fc17c1, 0xf0000, 0x3800000000000000000000000000000]
theorem veto6_0 : veto 128 (rows6.getD 0 0) 20283647543690955804222150410240 = true := by decide +kernel
theorem veto6_1 : veto 128 (rows6.getD 1 0) 18447307023662972928 = true := by decide +kernel
theorem veto6_2 : veto 128 (rows6.getD 2 0) 75557863725914323419136 = true := by decide +kernel
theorem veto6_3 : veto 128 (rows6.getD 3 0) 0 = true := by decide +kernel
theorem veto6_4 : veto 128 (rows6.getD 4 0) 42537892013546575346736091177135636480 = true := by decide +kernel
theorem veto6_5 : veto 128 (rows6.getD 5 0) 5194832164570987365792006434455552 = true := by decide +kernel
theorem veto6_6 : veto 128 (rows6.getD 6 0) 233945912397392430065573830403716808704 = true := by decide +kernel
theorem veto6_7 : veto 128 (rows6.getD 7 0) 57423355627376385648484323230057161 = true := by decide +kernel
theorem veto6_8 : veto 128 (rows6.getD 8 0) 6646459506263817295468342883219007021 = true := by decide +kernel
theorem veto6_9 : veto 128 (rows6.getD 9 0) 0 = true := by decide +kernel
theorem veto6_10 : veto 128 (rows6.getD 10 0) 0 = true := by decide +kernel
theorem veto6_11 : veto 128 (rows6.getD 11 0) 239261343486094506441295893471002886144 = true := by decide +kernel
theorem veto6_12 : veto 128 (rows6.getD 12 0) 11590454070520193526858412178244886572 = true := by decide +kernel
theorem veto6_13 : veto 128 (rows6.getD 13 0) 334996937082526232964968446539492759489 = true := by decide +kernel
theorem veto6_14 : veto 128 (rows6.getD 14 0) 983040 = true := by decide +kernel
theorem veto6_15 : veto 128 (rows6.getD 15 0) 4652297985247205555163324710981206016 = true := by decide +kernel

theorem served6 : Served high6 kept6 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto6_0
  · exact veto6_1
  · exact veto6_2
  · exact veto6_3
  · exact veto6_4
  · exact veto6_5
  · exact veto6_6
  · exact veto6_7
  · exact veto6_8
  · exact veto6_9
  · exact veto6_10
  · exact veto6_11
  · exact veto6_12
  · exact veto6_13
  · exact veto6_14
  · exact veto6_15

end T17.Maps.Walk
