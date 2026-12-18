import T17.MapWalkDash
import T17.MapWalkSlice15

/-! Original block 15, with 288 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active15 : List ℕ := [0x920000000000000000000508900010, 0x20000000000000030810000000000000, 0x0, 0xa11080308040000000000000, 0x6560084840000cac0708cc00000000, 0x2110c209006520000000e1010, 0x0, 0xa90020420014c52008c0000000000000, 0x1c0708828c100865002814006329028, 0x8180006000ca7c064d77798300, 0x48100000004002000442000000000240, 0xe6c6000773683e0034819b3ec0600077, 0x380001c0cc5, 0xf9437022c094a0043f00fc0000000000, 0x7e0000007e07e08100004802d, 0x34009f0000000000000000000]
theorem clip15_0 : secondTest 128 (rows15.getD 0 0) 85828668339231300927838505840598321680 758075341346084833765452485684625424 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip15_1 : secondTest 128 (rows15.getD 1 0) 53522196017777003324636557826517368832 42535295865117307988843022502030475264 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip15_2 : secondTest 128 (rows15.getD 2 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip15_3 : secondTest 128 (rows15.getD 3 0) 70288761454255808208311418880 49847034751945299419495137280 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip15_4 : secondTest 128 (rows15.getD 4 0) 21794017683397184444409596916793344000 526369750219560458305976085233270784 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip15_5 : secondTest 128 (rows15.getD 5 0) 1329228476449456219470285628127457616 163732231077840941860646686736 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip15_6 : secondTest 128 (rows15.getD 6 0) 33554432 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip15_7 : secondTest 128 (rows15.getD 7 0) 224640196328872047294433472062137827328 224640185553841934729158972883458850816 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip15_8 : secondTest 128 (rows15.getD 8 0) 2370138382545136233423680304334483497 2328431410142039258287501811370856488 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip15_9 : secondTest 128 (rows15.getD 9 0) 30542458391818166298388572242688 10260047498959004617672442348288 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip15_10 : secondTest 128 (rows15.getD 10 0) 95787492446330600885554896983463821888 95787492446327880788625706012538569280 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip15_11 : secondTest 128 (rows15.getD 11 0) 306752907725662936412761319702104932983 306750514398834481443375043403780718711 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip15_12 : secondTest 128 (rows15.getD 12 0) 3848292535493 3848292535493 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip15_13 : secondTest 128 (rows15.getD 13 0) 331348739932393207311304793114804224000 331327929223199818840199820788908425216 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip15_14 : secondTest 128 (rows15.getD 14 0) 623941122758357251432080837183 623921779945135242841499664429 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip15_15 : secondTest 128 (rows15.getD 15 0) 257508377574969976073140305920 257503541871691517556441481216 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim15 : trimmed high15 kept15 active15 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip15_0
  · exact clip15_1
  · exact clip15_2
  · exact clip15_3
  · exact clip15_4
  · exact clip15_5
  · exact clip15_6
  · exact clip15_7
  · exact clip15_8
  · exact clip15_9
  · exact clip15_10
  · exact clip15_11
  · exact clip15_12
  · exact clip15_13
  · exact clip15_14
  · exact clip15_15

end T17.Maps.Walk
