import T17.MapWalkBlocks
/-! Original block 24, with 170 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept24 : List ℕ := [0x0, 0x0, 0x0, 0x31900000000066c2000000000000000, 0x2000000000000840000000061000, 0x810008040600002018000000, 0xac084400020000000000000040000000, 0x407c1c2018ec7c000000080a0210001d, 0x3d8000000000000000000000034518b3, 0xc858b01806400000304800c000900000, 0x1a20000000000000003f280950300, 0x1001b00000000000000000000000000, 0x140000005b80b84006a00039805000d0, 0x33b080180000000000000000000000, 0x184000000000000, 0x0]
theorem veto24_0 : veto 128 (rows24.getD 0 0) 0 = true := by decide +kernel
theorem veto24_1 : veto 128 (rows24.getD 1 0) 0 = true := by decide +kernel
theorem veto24_2 : veto 128 (rows24.getD 2 0) 0 = true := by decide +kernel
theorem veto24_3 : veto 128 (rows24.getD 3 0) 4117491408818148638177783776788086784 = true := by decide +kernel
theorem veto24_4 : veto 128 (rows24.getD 4 0) 649037107316854048041462854455296 = true := by decide +kernel
theorem veto24_5 : veto 128 (rows24.getD 5 0) 39923604120104698819565846528 = true := by decide +kernel
theorem veto24_6 : veto 128 (rows24.getD 6 0) 228670132854345827093714576890463780864 = true := by decide +kernel
theorem veto24_7 : veto 128 (rows24.getD 7 0) 85715006991176569497597325728916963357 = true := by decide +kernel
theorem veto24_8 : veto 128 (rows24.getD 8 0) 81747521740772326183584134207296051379 = true := by decide +kernel
theorem veto24_9 : veto 128 (rows24.getD 9 0) 266306092888034663763273250910638178304 = true := by decide +kernel
theorem veto24_10 : veto 128 (rows24.getD 10 0) 8478047214326398237214291111772928 = true := by decide +kernel
theorem veto24_11 : veto 128 (rows24.getD 11 0) 1329775620844214468005253636065067008 = true := by decide +kernel
theorem veto24_12 : veto 128 (rows24.getD 12 0) 26584559944017065953231065533522116816 = true := by decide +kernel
theorem veto24_13 : veto 128 (rows24.getD 13 0) 268386992507960964597163652036952064 = true := by decide +kernel
theorem veto24_14 : veto 128 (rows24.getD 14 0) 109212290963734528 = true := by decide +kernel
theorem veto24_15 : veto 128 (rows24.getD 15 0) 0 = true := by decide +kernel

theorem served24 : Served high24 kept24 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto24_0
  · exact veto24_1
  · exact veto24_2
  · exact veto24_3
  · exact veto24_4
  · exact veto24_5
  · exact veto24_6
  · exact veto24_7
  · exact veto24_8
  · exact veto24_9
  · exact veto24_10
  · exact veto24_11
  · exact veto24_12
  · exact veto24_13
  · exact veto24_14
  · exact veto24_15

end T17.Maps.Walk
