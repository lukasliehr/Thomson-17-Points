import T17.MapWalkDash
import T17.MapWalkSlice49

/-! Original block 49, with 137 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active49 : List ℕ := [0x0, 0x280000000000000000000000000, 0x0, 0x2c042200000000000000000000000, 0xc000000000000000001244000000000, 0x1c0f0808280c000001c00000000, 0x10e3009040b400010000000000000, 0x58081000000000000020, 0x806000800000000000, 0x20018004000000000800000000000040, 0x402000000280, 0x50400010000000000000004000, 0x200000000, 0x1ea800400020008000000c000000020, 0xc600400368006003a900004000080106, 0x1e0021e00060004b880fa1f90010]
theorem clip49_0 : secondTest 128 (rows49.getD 0 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip49_1 : secondTest 128 (rows49.getD 1 0) 50706024009129176059868128215040 50706024009129176059868128215040 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip49_2 : secondTest 128 (rows49.getD 2 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip49_3 : secondTest 128 (rows49.getD 3 0) 14294830353318971657694959976316928 14284055323217031707782237999071232 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip49_4 : secondTest 128 (rows49.getD 4 0) 186091920043713522320648080888617238528 15950735949418990474846006055637352448 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip49_5 : secondTest 128 (rows49.getD 5 0) 241086521491313176544568439472160 35568648567535117803600241229824 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip49_6 : secondTest 128 (rows49.getD 6 0) 5480056373726184840024710390480896 5480056335040554000670266314719232 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip49_7 : secondTest 128 (rows49.getD 7 0) 10633823966279742700802579731095486496 415716977366623062065184 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip49_8 : secondTest 128 (rows49.getD 8 0) 93461343453629265702690518619654144 2368100911199952044032 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip49_9 : secondTest 128 (rows49.getD 9 0) 42605392229234259420672967758825128006 42543084627317760231998432799944081472 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip49_10 : secondTest 128 (rows49.getD 10 0) 36099303203146376 70506183131776 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip49_11 : secondTest 128 (rows49.getD 11 0) 170141189986889194402075838907047493632 6358060117327576817796225449984 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip49_12 : secondTest 128 (rows49.getD 12 0) 8623489024 8589934592 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip49_13 : secondTest 128 (rows49.getD 13 0) 2546842367511299745025271464661614624 2546821926026401008064741496317804576 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip49_14 : secondTest 128 (rows49.getD 14 0) 317022175343740287088383593750763929878 263188441509499358520774151861957034246 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip49_15 : secondTest 128 (rows49.getD 15 0) 608799684575530509860403968278544 608482771916028719473920684130320 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim49 : trimmed high49 kept49 active49 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip49_0
  · exact clip49_1
  · exact clip49_2
  · exact clip49_3
  · exact clip49_4
  · exact clip49_5
  · exact clip49_6
  · exact clip49_7
  · exact clip49_8
  · exact clip49_9
  · exact clip49_10
  · exact clip49_11
  · exact clip49_12
  · exact clip49_13
  · exact clip49_14
  · exact clip49_15

end T17.Maps.Walk
