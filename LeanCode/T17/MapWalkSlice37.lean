import T17.MapWalkBlocks
/-! Original block 37, with 628 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept37 : List ℕ := [0x50264000000004040000000000000000, 0x48244c404048442120260100290496, 0x141e83fdf7dc03403807efe6f7c06840, 0xf3fde81f7777f2060e0e73fc0f000000, 0x3a07f81f0ff7f19efefe2083ff7faffd, 0x99fc065f83ddffdbbb57307fdbfbf07e, 0x1eec001e07defdffe0d01bf0387f9c32, 0x3e91dcb17fbffbe0e01bf8183f80048, 0x500, 0xf078000143c000087868680021a00000, 0xd0078000028, 0xe20008003c200018586d000000600000, 0xf00b, 0x2000000818000000002020d80000000, 0x2a03fe9ebbf9f9f8000000087001c000, 0x4076403fbe787e8fa002c0380000]
theorem veto37_0 : veto 128 (rows37.getD 0 0) 106536845017632245952348764080439296000 = true := by decide +kernel
theorem veto37_1 : veto 128 (rows37.getD 1 0) 374581581785343281652848826608321686 = true := by decide +kernel
theorem veto37_2 : veto 128 (rows37.getD 2 0) 26743005938546333222550983438063659072 = true := by decide +kernel
theorem veto37_3 : veto 128 (rows37.getD 3 0) 324320762093018674901032549820640788480 = true := by decide +kernel
theorem veto37_4 : veto 128 (rows37.getD 4 0) 77136602332131628826327211237393281021 = true := by decide +kernel
theorem veto37_5 : veto 128 (rows37.getD 5 0) 204680471425386883031327213054292914302 = true := by decide +kernel
theorem veto37_6 : veto 128 (rows37.getD 6 0) 41102224311442547014920783300663417906 = true := by decide +kernel
theorem veto37_7 : veto 128 (rows37.getD 7 0) 5198093436011662066219865407617499208 = true := by decide +kernel
theorem veto37_8 : veto 128 (rows37.getD 8 0) 1280 = true := by decide +kernel
theorem veto37_9 : veto 128 (rows37.getD 9 0) 319637794711599760898248071648016072704 = true := by decide +kernel
theorem veto37_10 : veto 128 (rows37.getD 10 0) 14295664427048 = true := by decide +kernel
theorem veto37_11 : veto 128 (rows37.getD 11 0) 300405689325275603154225766275280273408 = true := by decide +kernel
theorem veto37_12 : veto 128 (rows37.getD 12 0) 61451 = true := by decide +kernel
theorem veto37_13 : veto 128 (rows37.getD 13 0) 2658456031648140517672365727378571264 = true := by decide +kernel
theorem veto37_14 : veto 128 (rows37.getD 14 0) 55848317021806975732620845776434741248 = true := by decide +kernel
theorem veto37_15 : veto 128 (rows37.getD 15 0) 1307443021912817661492480521535488 = true := by decide +kernel

theorem served37 : Served high37 kept37 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto37_0
  · exact veto37_1
  · exact veto37_2
  · exact veto37_3
  · exact veto37_4
  · exact veto37_5
  · exact veto37_6
  · exact veto37_7
  · exact veto37_8
  · exact veto37_9
  · exact veto37_10
  · exact veto37_11
  · exact veto37_12
  · exact veto37_13
  · exact veto37_14
  · exact veto37_15

end T17.Maps.Walk
