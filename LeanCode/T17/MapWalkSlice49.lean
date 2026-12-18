import T17.MapWalkBlocks
/-! Original block 49, with 204 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept49 : List ℕ := [0x0, 0x280000000000000000000000000, 0x0, 0x2c0ca200000000000000000000000, 0x8c000008000000000001644000000000, 0xbe2f0908684c001001c00000020, 0x10e3009240b404010004400000000, 0x8000000000058081841000000100020, 0x120000000000806400800200000800, 0x200d8004800000000800003000000046, 0x80402000100a88, 0x80000052600010000000000204004000, 0x202000000, 0x1ea81060202000a032042c000000020, 0xee80400378007003a900086000180116, 0x1e0421e00260004bc80fe1f90010]
theorem veto49_0 : veto 128 (rows49.getD 0 0) 0 = true := by decide +kernel
theorem veto49_1 : veto 128 (rows49.getD 1 0) 50706024009129176059868128215040 = true := by decide +kernel
theorem veto49_2 : veto 128 (rows49.getD 2 0) 0 = true := by decide +kernel
theorem veto49_3 : veto 128 (rows49.getD 3 0) 14294830353318971657694959976316928 = true := by decide +kernel
theorem veto49_4 : veto 128 (rows49.getD 4 0) 186091920043713522320648080888617238528 = true := by decide +kernel
theorem veto49_5 : veto 128 (rows49.getD 5 0) 241086521491313176544568439472160 = true := by decide +kernel
theorem veto49_6 : veto 128 (rows49.getD 6 0) 5480056373726184840024710390480896 = true := by decide +kernel
theorem veto49_7 : veto 128 (rows49.getD 7 0) 10633823966279742700802579731095486496 = true := by decide +kernel
theorem veto49_8 : veto 128 (rows49.getD 8 0) 93461343453629265702690518619654144 = true := by decide +kernel
theorem veto49_9 : veto 128 (rows49.getD 9 0) 42605392229234259420672967758825128006 = true := by decide +kernel
theorem veto49_10 : veto 128 (rows49.getD 10 0) 36099303203146376 = true := by decide +kernel
theorem veto49_11 : veto 128 (rows49.getD 11 0) 170141189986889194402075838907047493632 = true := by decide +kernel
theorem veto49_12 : veto 128 (rows49.getD 12 0) 8623489024 = true := by decide +kernel
theorem veto49_13 : veto 128 (rows49.getD 13 0) 2546842367511299745025271464661614624 = true := by decide +kernel
theorem veto49_14 : veto 128 (rows49.getD 14 0) 317022175343740287088383593750763929878 = true := by decide +kernel
theorem veto49_15 : veto 128 (rows49.getD 15 0) 608799684575530509860403968278544 = true := by decide +kernel

theorem served49 : Served high49 kept49 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto49_0
  · exact veto49_1
  · exact veto49_2
  · exact veto49_3
  · exact veto49_4
  · exact veto49_5
  · exact veto49_6
  · exact veto49_7
  · exact veto49_8
  · exact veto49_9
  · exact veto49_10
  · exact veto49_11
  · exact veto49_12
  · exact veto49_13
  · exact veto49_14
  · exact veto49_15

end T17.Maps.Walk
