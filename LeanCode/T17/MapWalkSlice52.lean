import T17.MapWalkBlocks
/-! Original block 52, with 456 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept52 : List ℕ := [0x2ffef65fefe6fc3e67717f7802fba, 0x6de00ee2300225304800004000070000, 0x7eb, 0x0, 0x0, 0x990102000000000000000003d8000000, 0x10803000690b0fe6c0000000000001, 0x0, 0x8001efdaa9e151c0e4000e0000000000, 0x6607f9c520c504000a53600000000346, 0x2b0b500580d60b8bc7bb6d8f6dfee971, 0x7bd6d16fd7ce6, 0x800c0003600208000e60c00000303000, 0x8045440201b01240000006000c0000, 0x4d49c4502211393980a4a0db80000000, 0xfe97eb58dfee520780e70000d80c0bf4]
theorem veto52_0 : veto 128 (rows52.getD 0 0) 15575575263096433321162248822992826 = true := by decide +kernel
theorem veto52_1 : veto 128 (rows52.getD 1 0) 146049227911024684823687553468433104896 = true := by decide +kernel
theorem veto52_2 : veto 128 (rows52.getD 2 0) 2027 = true := by decide +kernel
theorem veto52_3 : veto 128 (rows52.getD 3 0) 0 = true := by decide +kernel
theorem veto52_4 : veto 128 (rows52.getD 4 0) 0 = true := by decide +kernel
theorem veto52_5 : veto 128 (rows52.getD 5 0) 203377116216769870685251858630233292800 = true := by decide +kernel
theorem veto52_6 : veto 128 (rows52.getD 6 0) 85676701244614790978256238878392321 = true := by decide +kernel
theorem veto52_7 : veto 128 (rows52.getD 7 0) 0 = true := by decide +kernel
theorem veto52_8 : veto 128 (rows52.getD 8 0) 170151240577537828457282482603955322880 = true := by decide +kernel
theorem veto52_9 : veto 128 (rows52.getD 9 0) 135622667586152184996555201958381617990 = true := by decide +kernel
theorem veto52_10 : veto 128 (rows52.getD 10 0) 57215542112977216250783797548368718193 = true := by decide +kernel
theorem veto52_11 : veto 128 (rows52.getD 11 0) 2178601071770854 = true := by decide +kernel
theorem veto52_12 : veto 128 (rows52.getD 12 0) 170203491290169153780478940286087606272 = true := by decide +kernel
theorem veto52_13 : veto 128 (rows52.getD 13 0) 666018872291171290302481446619316224 = true := by decide +kernel
theorem veto52_14 : veto 128 (rows52.getD 14 0) 102733575047190193807508798619862958080 = true := by decide +kernel
theorem veto52_15 : veto 128 (rows52.getD 15 0) 338412721162645818994981862749019835380 = true := by decide +kernel

theorem served52 : Served high52 kept52 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto52_0
  · exact veto52_1
  · exact veto52_2
  · exact veto52_3
  · exact veto52_4
  · exact veto52_5
  · exact veto52_6
  · exact veto52_7
  · exact veto52_8
  · exact veto52_9
  · exact veto52_10
  · exact veto52_11
  · exact veto52_12
  · exact veto52_13
  · exact veto52_14
  · exact veto52_15

end T17.Maps.Walk
