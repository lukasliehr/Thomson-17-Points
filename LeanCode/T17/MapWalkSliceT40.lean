import T17.MapWalkDash
import T17.MapWalkSlice40

/-! Original block 40, with 70 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active40 : List ℕ := [0xc0008e4001cb00000000000000000000, 0x102724000000000002018808c5d6, 0x8000000000000019b818608000200000, 0x644, 0x0, 0x0, 0x0, 0x0, 0x1800000000000000000000000000, 0x0, 0x8040000000000000000000000000000, 0x0, 0x4000000, 0x0, 0x2200000000182000000011000000000, 0x103c10]
theorem clip40_0 : secondTest 128 (rows40.getD 0 0) 265848484331542433252822617275947288080 255214660364024863998851876861511729152 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip40_1 : secondTest 128 (rows40.getD 1 0) 327619593456836604375358320985558 327619593456836604373983927256534 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip40_2 : secondTest 128 (rows40.getD 2 0) 170141183460469232206121364398277132288 170141183460469232206121364363916869632 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip40_3 : secondTest 128 (rows40.getD 3 0) 1620 1604 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip40_4 : secondTest 128 (rows40.getD 4 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip40_5 : secondTest 128 (rows40.getD 5 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip40_6 : secondTest 128 (rows40.getD 6 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip40_7 : secondTest 128 (rows40.getD 7 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip40_8 : secondTest 128 (rows40.getD 8 0) 85071078508065103505933826591972917248 486777830487640090174734030864384 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip40_9 : secondTest 128 (rows40.getD 9 0) 34359738368 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip40_10 : secondTest 128 (rows40.getD 10 0) 10992092449518230089599060728958943232 10654593153713466293744578467559636992 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip40_11 : secondTest 128 (rows40.getD 11 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip40_12 : secondTest 128 (rows40.getD 12 0) 72057594105036800 67108864 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip40_13 : secondTest 128 (rows40.getD 13 0) 140737488355328 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip40_14 : secondTest 128 (rows40.getD 14 0) 87895202488929989879966630275335618560 2824609491044769063382978854379323392 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip40_15 : secondTest 128 (rows40.getD 15 0) 1195024 1063952 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim40 : trimmed high40 kept40 active40 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip40_0
  · exact clip40_1
  · exact clip40_2
  · exact clip40_3
  · exact clip40_4
  · exact clip40_5
  · exact clip40_6
  · exact clip40_7
  · exact clip40_8
  · exact clip40_9
  · exact clip40_10
  · exact clip40_11
  · exact clip40_12
  · exact clip40_13
  · exact clip40_14
  · exact clip40_15

end T17.Maps.Walk
