import T17.MapWalkDash
import T17.MapWalkSlice24

/-! Original block 24, with 120 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active24 : List ℕ := [0x0, 0x0, 0x0, 0x1190000000002280000000000000000, 0x2000000000000840000000021000, 0x810000040400000010000000, 0x2c084400000000000000000000000000, 0x401c1c2010ec3c000000080a0000001d, 0x158000000000000000000000004518b3, 0xc858b018000000003048008000000000, 0x1a200000000000000027000910100, 0x900000000000000000000000000, 0x1b80b84004a0003180500080, 0x113080080000000000000000000000, 0x84000000000000, 0x0]
theorem clip24_0 : secondTest 128 (rows24.getD 0 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip24_1 : secondTest 128 (rows24.getD 1 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip24_2 : secondTest 128 (rows24.getD 2 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip24_3 : secondTest 128 (rows24.getD 3 0) 4117491408818148638177783776788086784 1459035417248296746219798156183339008 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip24_4 : secondTest 128 (rows24.getD 4 0) 649037107316854048041462854455296 649037107316854048041462854193152 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip24_5 : secondTest 128 (rows24.getD 5 0) 39923604120104698819565846528 39923566341028720536755109888 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip24_6 : secondTest 128 (rows24.getD 6 0) 228670132854345827093714576890463780864 58528949393257625342384583036056371200 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip24_7 : secondTest 128 (rows24.getD 7 0) 85715006991176569497597325728916963357 85216546490281043735232733874185306141 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip24_8 : secondTest 128 (rows24.getD 8 0) 81747521740772326183584134207296051379 28578401909375691267431851796031936691 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip24_9 : secondTest 128 (rows24.getD 9 0) 266306092888034663763273250910638178304 266306092886100382451889843956220952576 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip24_10 : secondTest 128 (rows24.getD 10 0) 8478047214326398237214291111772928 8478047214326398237212631106650368 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip24_11 : secondTest 128 (rows24.getD 11 0) 1329775620844214468005253636065067008 182541686432865033815525261574144 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip24_12 : secondTest 128 (rows24.getD 12 0) 26584559944017065953231065533522116816 8511707866444724707093643392 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip24_13 : secondTest 128 (rows24.getD 13 0) 268386992507960964597163652036952064 89252745936749254271340429082361856 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip24_14 : secondTest 128 (rows24.getD 14 0) 109212290963734528 37154696925806592 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip24_15 : secondTest 128 (rows24.getD 15 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim24 : trimmed high24 kept24 active24 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip24_0
  · exact clip24_1
  · exact clip24_2
  · exact clip24_3
  · exact clip24_4
  · exact clip24_5
  · exact clip24_6
  · exact clip24_7
  · exact clip24_8
  · exact clip24_9
  · exact clip24_10
  · exact clip24_11
  · exact clip24_12
  · exact clip24_13
  · exact clip24_14
  · exact clip24_15

end T17.Maps.Walk
