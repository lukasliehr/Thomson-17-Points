import T17.MapWalkDash
import T17.MapWalkSlice8

/-! Original block 8, with 255 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active8 : List ℕ := [0x20c2fc0c0044160ef82e108c360421bc, 0x1b810040010084804000000014003708, 0x99800008000, 0x7900424c0083a06d800080fd80000000, 0xf9d280a03ec900001101000450103000, 0x213640b7, 0x0, 0x0, 0x0, 0x0, 0x45be1806000000000000000000000000, 0x60000000000000000000000003704cfd, 0x22e001c643072c0897380de7480920, 0x8000608100102000000000000000000, 0xc43800000000000000102000e0800002, 0xe3c420010f8b]
theorem clip8_0 : secondTest 128 (rows8.getD 0 0) 43547713573868188513820667468273492412 43547713573713446008909712359422173628 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip8_1 : secondTest 128 (rows8.getD 1 0) 126946471600999765162906746516672624398 36558967251856232973392841956330059528 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip8_2 : secondTest 128 (rows8.getD 2 0) 4838065254344171817304832 10548439711744 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip8_3 : secondTest 128 (rows8.getD 3 0) 163579464891814830817383842993298997249 160837932150508139596623685384425963520 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip8_4 : secondTest 128 (rows8.getD 4 0) 332112300509975814875345549922344660992 332070762135102700551038837771335643136 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip8_5 : secondTest 128 (rows8.getD 5 0) 557203639 557203639 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip8_6 : secondTest 128 (rows8.getD 6 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip8_7 : secondTest 128 (rows8.getD 7 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip8_8 : secondTest 128 (rows8.getD 8 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip8_9 : secondTest 128 (rows8.getD 9 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip8_10 : secondTest 128 (rows8.getD 10 0) 92709603037815336022099242278495191040 92703755365480275205459681757190160384 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip8_11 : secondTest 128 (rows8.getD 11 0) 127605887595351923798765477786970770685 127605887595351923798765477786970770685 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip8_12 : secondTest 128 (rows8.getD 12 0) 181081493847785185311231917022518561 181081493528628471190986852126951712 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip8_13 : secondTest 128 (rows8.getD 13 0) 10633946379052876239739105761843740672 10633946299515227535061802382163705856 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip8_14 : secondTest 128 (rows8.getD 14 0) 260819455797921461436348430397149937666 260819455797921461436348430397149806594 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip8_15 : secondTest 128 (rows8.getD 15 0) 250435785011083 250431490035595 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim8 : trimmed high8 kept8 active8 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip8_0
  · exact clip8_1
  · exact clip8_2
  · exact clip8_3
  · exact clip8_4
  · exact clip8_5
  · exact clip8_6
  · exact clip8_7
  · exact clip8_8
  · exact clip8_9
  · exact clip8_10
  · exact clip8_11
  · exact clip8_12
  · exact clip8_13
  · exact clip8_14
  · exact clip8_15

end T17.Maps.Walk
