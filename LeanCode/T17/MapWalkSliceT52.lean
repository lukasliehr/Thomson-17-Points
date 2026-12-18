import T17.MapWalkDash
import T17.MapWalkSlice52

/-! Original block 52, with 389 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active52 : List ℕ := [0x2ffef65fefe6fc3c67715b5802fba, 0x6dc006e0200224304800000000070000, 0x76b, 0x0, 0x0, 0x810102000000000000000002d8000000, 0x10801000210b0462c0000000000001, 0x0, 0x8001efda898141c024000e0000000000, 0x660501c5004000000a53600000000346, 0x2303400180d60b09873b6d8f6dfee861, 0x3bd6d16f97ce6, 0x80001600208000e00c00000303000, 0x5400201b01240000006000c0000, 0x4d09c450221139398084a0db80000000, 0xf697eb58dfae520400e70000980c0bf4]
theorem clip52_0 : secondTest 128 (rows52.getD 0 0) 15575575263096433321162248822992826 15575575263096433312155039871020986 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip52_1 : secondTest 128 (rows52.getD 1 0) 146049227911024684823687553468433104896 145882911988866651218174506576680255488 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip52_2 : secondTest 128 (rows52.getD 2 0) 2027 1899 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip52_3 : secondTest 128 (rows52.getD 3 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip52_4 : secondTest 128 (rows52.getD 4 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip52_5 : secondTest 128 (rows52.getD 5 0) 203377116216769870685251858630233292800 171475644317931889735560489179210055680 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip52_6 : secondTest 128 (rows52.getD 6 0) 85676701244614790978256238878392321 85674165856371463081412721081581569 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip52_7 : secondTest 128 (rows52.getD 7 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip52_8 : secondTest 128 (rows52.getD 8 0) 170151240577537828457282482603955322880 170151240567518175692617652034384953344 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip52_9 : secondTest 128 (rows52.getD 9 0) 135622667586152184996555201958381617990 135607252944789083389275282689394475846 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip52_10 : secondTest 128 (rows52.getD 10 0) 57215542112977216250783797548368718193 46539854936363299760016519167607760993 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip52_11 : secondTest 128 (rows52.getD 11 0) 2178601071770854 1052701164666086 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip52_12 : secondTest 128 (rows52.getD 12 0) 170203491290169153780478940286087606272 41538483809457709721817800034496512 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip52_13 : secondTest 128 (rows52.getD 13 0) 666018872291171290302481446619316224 106483271429589886094918221037568 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip52_14 : secondTest 128 (rows52.getD 14 0) 102733575047190193807508798619862958080 102401268048243964839273839655538130944 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip52_15 : secondTest 128 (rows52.getD 15 0) 338412721162645818994981862749019835380 327778897196289120694732465740538711028 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim52 : trimmed high52 kept52 active52 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip52_0
  · exact clip52_1
  · exact clip52_2
  · exact clip52_3
  · exact clip52_4
  · exact clip52_5
  · exact clip52_6
  · exact clip52_7
  · exact clip52_8
  · exact clip52_9
  · exact clip52_10
  · exact clip52_11
  · exact clip52_12
  · exact clip52_13
  · exact clip52_14
  · exact clip52_15

end T17.Maps.Walk
