import T17.MapWalkDash
import T17.MapWalkSlice37

/-! Original block 37, with 516 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active37 : List ℕ := [0x50064000000000000000000000000000, 0x40240c000000400020000000280096, 0x101e03f9f7d803401807efe2f7806000, 0xf3fde81b7777e006060e53fc05000000, 0x2a07f01c0ff4110cfefc2003ff7faffd, 0x81f8061b83ddff9bbb17306fcbbbf07e, 0x1cec001a07de7cfee0d01be0387f1c32, 0x3281d8b076ae7be0a01bb0183b80048, 0x0, 0xf040000143c000006868280000a00000, 0xc0078000028, 0xe20000003c0000181045000000600000, 0xe00b, 0x8000000002020800000000, 0x803fe9eb3f9f9f8000000005001c000, 0x4056003fbc783e8fa002c0380000]
theorem clip37_0 : secondTest 128 (rows37.getD 0 0) 106536845017632245952348764080439296000 106370691518159112504982880424485191680 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip37_1 : secondTest 128 (rows37.getD 1 0) 374581581785343281652848826608321686 333038116429911780133892905312452758 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip37_2 : secondTest 128 (rows37.getD 2 0) 26743005938546333222550983438063659072 21423497490059916554479838031505285120 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip37_3 : secondTest 128 (rows37.getD 3 0) 324320762093018674901032549820640788480 324320761776105939840802011856007856128 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip37_4 : secondTest 128 (rows37.getD 4 0) 77136602332131628826327211237393281021 55868791902606970822933688964909871101 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip37_5 : secondTest 128 (rows37.getD 5 0) 204680471425386883031327213054292914302 172758224951599710620537130076346249342 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip37_6 : secondTest 128 (rows37.getD 6 0) 41102224311442547014920783300663417906 38443768002959456008332784479265299506 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip37_7 : secondTest 128 (rows37.getD 7 0) 5198093436011662066219865407617499208 4195975066584871682926407103892947016 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip37_8 : secondTest 128 (rows37.getD 8 0) 1280 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip37_9 : secondTest 128 (rows37.getD 9 0) 319637794711599760898248071648016072704 319347026087521810402323419389998661632 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip37_10 : secondTest 128 (rows37.getD 10 0) 14295664427048 13196152799272 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip37_11 : secondTest 128 (rows37.getD 11 0) 300405689325275603154225766275280273408 300405527065960088309435300793880150016 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip37_12 : secondTest 128 (rows37.getD 12 0) 61451 57355 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip37_13 : secondTest 128 (rows37.getD 13 0) 2658456031648140517672365727378571264 154742504911237717698805760 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip37_14 : secondTest 128 (rows37.getD 14 0) 55848317021806975732620845776434741248 10654565162643955975320645142208167936 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip37_15 : secondTest 128 (rows37.getD 15 0) 1307443021912817661492480521535488 1304887913662283291953331011321856 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim37 : trimmed high37 kept37 active37 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip37_0
  · exact clip37_1
  · exact clip37_2
  · exact clip37_3
  · exact clip37_4
  · exact clip37_5
  · exact clip37_6
  · exact clip37_7
  · exact clip37_8
  · exact clip37_9
  · exact clip37_10
  · exact clip37_11
  · exact clip37_12
  · exact clip37_13
  · exact clip37_14
  · exact clip37_15

end T17.Maps.Walk
