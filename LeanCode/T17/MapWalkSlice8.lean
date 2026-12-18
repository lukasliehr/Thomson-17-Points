import T17.MapWalkBlocks
/-! Original block 8, with 317 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept8 : List ℕ := [0x20c2fc0c00c4160ef82f118c360d21bc, 0x5f81004807488480400000001400370e, 0x400800b0009b800008300, 0x7b10424c0083e06d940080ff98000001, 0xf9da80a03ecd0000110108ce50107000, 0x213640b7, 0x0, 0x0, 0x0, 0x0, 0x45bf3856006020000000000000000000, 0x60000000000000000000000003704cfd, 0x22e001c74b073c2c973c0de7c81d21, 0x8000609110102400000000000000000, 0xc43800000000000000102000e0820002, 0xe3c520012f8b]
theorem veto8_0 : veto 128 (rows8.getD 0 0) 43547713573868188513820667468273492412 = true := by decide +kernel
theorem veto8_1 : veto 128 (rows8.getD 1 0) 126946471600999765162906746516672624398 = true := by decide +kernel
theorem veto8_2 : veto 128 (rows8.getD 2 0) 4838065254344171817304832 = true := by decide +kernel
theorem veto8_3 : veto 128 (rows8.getD 3 0) 163579464891814830817383842993298997249 = true := by decide +kernel
theorem veto8_4 : veto 128 (rows8.getD 4 0) 332112300509975814875345549922344660992 = true := by decide +kernel
theorem veto8_5 : veto 128 (rows8.getD 5 0) 557203639 = true := by decide +kernel
theorem veto8_6 : veto 128 (rows8.getD 6 0) 0 = true := by decide +kernel
theorem veto8_7 : veto 128 (rows8.getD 7 0) 0 = true := by decide +kernel
theorem veto8_8 : veto 128 (rows8.getD 8 0) 0 = true := by decide +kernel
theorem veto8_9 : veto 128 (rows8.getD 9 0) 0 = true := by decide +kernel
theorem veto8_10 : veto 128 (rows8.getD 10 0) 92709603037815336022099242278495191040 = true := by decide +kernel
theorem veto8_11 : veto 128 (rows8.getD 11 0) 127605887595351923798765477786970770685 = true := by decide +kernel
theorem veto8_12 : veto 128 (rows8.getD 12 0) 181081493847785185311231917022518561 = true := by decide +kernel
theorem veto8_13 : veto 128 (rows8.getD 13 0) 10633946379052876239739105761843740672 = true := by decide +kernel
theorem veto8_14 : veto 128 (rows8.getD 14 0) 260819455797921461436348430397149937666 = true := by decide +kernel
theorem veto8_15 : veto 128 (rows8.getD 15 0) 250435785011083 = true := by decide +kernel

theorem served8 : Served high8 kept8 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto8_0
  · exact veto8_1
  · exact veto8_2
  · exact veto8_3
  · exact veto8_4
  · exact veto8_5
  · exact veto8_6
  · exact veto8_7
  · exact veto8_8
  · exact veto8_9
  · exact veto8_10
  · exact veto8_11
  · exact veto8_12
  · exact veto8_13
  · exact veto8_14
  · exact veto8_15

end T17.Maps.Walk
