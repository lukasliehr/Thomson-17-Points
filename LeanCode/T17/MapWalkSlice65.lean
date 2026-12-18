import T17.MapWalkBlocks
/-! Original block 65, with 148 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept65 : List ℕ := [0x208200000220b60a800000, 0x19b8d8ecac0000000000000000000000, 0x84040000100000000000000000000000, 0x10000000008, 0x1800000, 0x40000000180000800000000000, 0xb4003120004018020400000400000000, 0x8004000000000000000000003d8, 0x100080080000, 0x48820100, 0x0, 0x81010000001a000004a000000100200, 0xb8820000000000105b98130428282020, 0x40b01250000000040000000005000ff7, 0x100000004020000000812, 0x81400008100000000801004000000020]
theorem veto65_0 : veto 128 (rows65.getD 0 0) 39299533871040103654096896 = true := by decide +kernel
theorem veto65_1 : veto 128 (rows65.getD 1 0) 34190482268145468922711384334897512448 = true := by decide +kernel
theorem veto65_2 : veto 128 (rows65.getD 2 0) 175478864635994794690958175041918861312 = true := by decide +kernel
theorem veto65_3 : veto 128 (rows65.getD 3 0) 1099511627784 = true := by decide +kernel
theorem veto65_4 : veto 128 (rows65.getD 4 0) 25165824 = true := by decide +kernel
theorem veto65_5 : veto 128 (rows65.getD 5 0) 5070602401355639604493330415616 = true := by decide +kernel
theorem veto65_6 : veto 128 (rows65.getD 6 0) 239262035614734121137427490938598457344 = true := by decide +kernel
theorem veto65_7 : veto 128 (rows65.getD 7 0) 162279083869841929475976396276696 = true := by decide +kernel
theorem veto65_8 : veto 128 (rows65.getD 8 0) 17594334052352 = true := by decide +kernel
theorem veto65_9 : veto 128 (rows65.getD 9 0) 1216479488 = true := by decide +kernel
theorem veto65_10 : veto 128 (rows65.getD 10 0) 0 = true := by decide +kernel
theorem veto65_11 : veto 128 (rows65.getD 11 0) 10717225234571507156491430500217389568 = true := by decide +kernel
theorem veto65_12 : veto 128 (rows65.getD 12 0) 245252949816034048507757414956220817440 = true := by decide +kernel
theorem veto65_13 : veto 128 (rows65.getD 13 0) 85984807398962612473466634040846061559 = true := by decide +kernel
theorem veto65_14 : veto 128 (rows65.getD 14 0) 1208925820742728104806418 = true := by decide +kernel
theorem veto65_15 : veto 128 (rows65.getD 15 0) 171802719093977436844650026891340677152 = true := by decide +kernel

theorem served65 : Served high65 kept65 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto65_0
  · exact veto65_1
  · exact veto65_2
  · exact veto65_3
  · exact veto65_4
  · exact veto65_5
  · exact veto65_6
  · exact veto65_7
  · exact veto65_8
  · exact veto65_9
  · exact veto65_10
  · exact veto65_11
  · exact veto65_12
  · exact veto65_13
  · exact veto65_14
  · exact veto65_15

end T17.Maps.Walk
