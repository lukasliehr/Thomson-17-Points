import T17.MapWalkBlocks
/-! Original block 69, with 323 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept69 : List ℕ := [0x80120a70000900000000140, 0x400204bd0400480, 0x8200080000080018004a44d40040000, 0x0, 0x8000000000000020000000000000000, 0x5fee7f6bb4001800008000136f2, 0x1b9000020000000000000000000000, 0x384228000812003cc0c8880340018000, 0x180400800, 0xab4002eb000005e000028c0000f00, 0x9380cf8ffbda00200d8f408000f1f28e, 0x10168601dfe64b000008000000000080, 0xd39b0680117047803e05b80000000042, 0x84000af2d0080000000000000000043b, 0x40030046000010000002b01088, 0x10376d000000001401701bd12820200]
theorem veto69_0 : veto 128 (rows69.getD 0 0) 2477243200724245646789312832 = true := by decide +kernel
theorem veto69_1 : veto 128 (rows69.getD 1 0) 288265886140204160 = true := by decide +kernel
theorem veto69_2 : veto 128 (rows69.getD 2 0) 10799987606957847783759874315155406848 = true := by decide +kernel
theorem veto69_3 : veto 128 (rows69.getD 3 0) 0 = true := by decide +kernel
theorem veto69_4 : veto 128 (rows69.getD 4 0) 10633823966279327020123944629661859840 = true := by decide +kernel
theorem veto69_5 : veto 128 (rows69.getD 5 0) 121607790614165081781915304933106 = true := by decide +kernel
theorem veto69_6 : veto 128 (rows69.getD 6 0) 143112682782336206154061942523691008 = true := by decide +kernel
theorem veto69_7 : veto 128 (rows69.getD 7 0) 74780270655500375436933136919159734272 = true := by decide +kernel
theorem veto69_8 : veto 128 (rows69.getD 8 0) 6446647296 = true := by decide +kernel
theorem veto69_9 : veto 128 (rows69.getD 9 0) 55573816763086979769077379197046528 = true := by decide +kernel
theorem veto69_10 : veto 128 (rows69.getD 10 0) 196065339244634570573996056680542106254 = true := by decide +kernel
theorem veto69_11 : veto 128 (rows69.getD 11 0) 21384596454855036318549512467957940352 = true := by decide +kernel
theorem veto69_12 : veto 128 (rows69.getD 12 0) 281272044964749553713415682638210924610 = true := by decide +kernel
theorem veto69_13 : veto 128 (rows69.getD 13 0) 175458317505302813641373160395306435643 = true := by decide +kernel
theorem veto69_14 : veto 128 (rows69.getD 14 0) 5071531186508039945667824586888 = true := by decide +kernel
theorem veto69_15 : veto 128 (rows69.getD 15 0) 1347214690151554242946549710233666048 = true := by decide +kernel

theorem served69 : Served high69 kept69 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto69_0
  · exact veto69_1
  · exact veto69_2
  · exact veto69_3
  · exact veto69_4
  · exact veto69_5
  · exact veto69_6
  · exact veto69_7
  · exact veto69_8
  · exact veto69_9
  · exact veto69_10
  · exact veto69_11
  · exact veto69_12
  · exact veto69_13
  · exact veto69_14
  · exact veto69_15

end T17.Maps.Walk
