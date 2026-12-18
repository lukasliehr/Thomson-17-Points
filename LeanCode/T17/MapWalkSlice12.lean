import T17.MapWalkBlocks
/-! Original block 12, with 218 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept12 : List ℕ := [0x334008a000000000000000000000000, 0x650000000000000000000000000d0400, 0x240000001c0580e286d000a00000cd00, 0x80000000007e32398af4400002c00000, 0xf6, 0x114c0000478c200000000000000, 0x1243040000000000000000000000, 0x10000000018400023618, 0x166f39c000001c20000000000000000, 0x80089c31800004000000000000043000, 0x20000860800000000008d86080005860, 0x478c2000000000021218, 0x0, 0x33000000000000000000000000000000, 0x44d0014431f004431b005, 0x2cc62200a218cc00403100000000000]
theorem veto12_0 : veto 128 (rows12.getD 0 0) 4257694357484985623873594899025625088 = true := by decide +kernel
theorem veto12_1 : veto 128 (rows12.getD 1 0) 134252027574276503163284513088315655168 = true := by decide +kernel
theorem veto12_2 : veto 128 (rows12.getD 2 0) 47852207856929204970221022296638803200 = true := by decide +kernel
theorem veto12_3 : veto 128 (rows12.getD 3 0) 170141183460621793564760000915943981056 = true := by decide +kernel
theorem veto12_4 : veto 128 (rows12.getD 4 0) 246 = true := by decide +kernel
theorem veto12_5 : veto 128 (rows12.getD 5 0) 21926393996939709822580373323776 = true := by decide +kernel
theorem veto12_6 : veto 128 (rows12.getD 6 0) 370392897694225063630092866945024 = true := by decide +kernel
theorem veto12_7 : veto 128 (rows12.getD 7 0) 75557863727580770874904 = true := by decide +kernel
theorem veto12_8 : veto 128 (rows12.getD 8 0) 1863783260482516173198434630077775872 = true := by decide +kernel
theorem veto12_9 : veto 128 (rows12.getD 9 0) 170185889813029743358852325816725155840 = true := by decide +kernel
theorem veto12_10 : veto 128 (rows12.getD 10 0) 42535465769911819772796284992762173536 = true := by decide +kernel
theorem veto12_11 : veto 128 (rows12.getD 11 0) 337872870297073361228312 = true := by decide +kernel
theorem veto12_12 : veto 128 (rows12.getD 12 0) 0 = true := by decide +kernel
theorem veto12_13 : veto 128 (rows12.getD 13 0) 67790627785030709518094160074297573376 = true := by decide +kernel
theorem veto12_14 : veto 128 (rows12.getD 14 0) 5199326957684269583020037 = true := by decide +kernel
theorem veto12_15 : veto 128 (rows12.getD 15 0) 3719674765288704225820474941598859264 = true := by decide +kernel

theorem served12 : Served high12 kept12 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto12_0
  · exact veto12_1
  · exact veto12_2
  · exact veto12_3
  · exact veto12_4
  · exact veto12_5
  · exact veto12_6
  · exact veto12_7
  · exact veto12_8
  · exact veto12_9
  · exact veto12_10
  · exact veto12_11
  · exact veto12_12
  · exact veto12_13
  · exact veto12_14
  · exact veto12_15

end T17.Maps.Walk
