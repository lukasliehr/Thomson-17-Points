import T17.MapWalkDash
import T17.MapWalkSlice6

/-! Original block 6, with 178 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active6 : List ℕ := [0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xb0004003a000058002ec000000000000, 0xb0f3080003403a00e009ce3a08200, 0x1000e8000040280e00008000000640c, 0x0, 0x0, 0xb4000a00180001018000230000000000, 0xb82d817098a06fc0fe0022383fe02c, 0xfc06103086f01f00000280c295fc17c1, 0x60000, 0x0]
theorem clip6_0 : secondTest 128 (rows6.getD 0 0) 20283647543690955804222150410240 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip6_1 : secondTest 128 (rows6.getD 1 0) 18447307023662972928 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip6_2 : secondTest 128 (rows6.getD 2 0) 75557863725914323419136 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip6_3 : secondTest 128 (rows6.getD 3 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip6_4 : secondTest 128 (rows6.getD 4 0) 42537892013546575346736091177135636480 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip6_5 : secondTest 128 (rows6.getD 5 0) 5194832164570987365792006434455552 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip6_6 : secondTest 128 (rows6.getD 6 0) 233945912397392430065573830403716808704 233945425619561942425411598075648016384 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip6_7 : secondTest 128 (rows6.getD 7 0) 57423355627376385648484323230057161 57423344154065450721065767528333824 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip6_8 : secondTest 128 (rows6.getD 8 0) 6646459506263817295468342883219007021 1329522090729016347460529846824756236 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip6_9 : secondTest 128 (rows6.getD 9 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip6_10 : secondTest 128 (rows6.getD 10 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip6_11 : secondTest 128 (rows6.getD 11 0) 239261343486094506441295893471002886144 239261242072808538625138429435486142464 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip6_12 : secondTest 128 (rows6.getD 12 0) 11590454070520193526858412178244886572 956305585682372413622714021118468140 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip6_13 : secondTest 128 (rows6.getD 13 0) 334996937082526232964968446539492759489 334996937082216747955074973507985872833 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip6_14 : secondTest 128 (rows6.getD 14 0) 983040 393216 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip6_15 : secondTest 128 (rows6.getD 15 0) 4652297985247205555163324710981206016 0 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim6 : trimmed high6 kept6 active6 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip6_0
  · exact clip6_1
  · exact clip6_2
  · exact clip6_3
  · exact clip6_4
  · exact clip6_5
  · exact clip6_6
  · exact clip6_7
  · exact clip6_8
  · exact clip6_9
  · exact clip6_10
  · exact clip6_11
  · exact clip6_12
  · exact clip6_13
  · exact clip6_14
  · exact clip6_15

end T17.Maps.Walk
