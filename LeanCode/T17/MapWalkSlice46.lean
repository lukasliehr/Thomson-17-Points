import T17.MapWalkBlocks
/-! Original block 46, with 565 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept46 : List ℕ := [0x480130259a000000000000000000000, 0x80000400000, 0x804d6458dcd8df33e4fd8448004a000, 0x96c56b05b8eec4f86d8f602a0286c810, 0x1a4bae101000000010100001e68ab617, 0xf86bef8193f17f72705fa27f3, 0x680d000000000000fa0290024000000, 0x111000000000018000d8d06000008, 0x200241800000009029204800000, 0x490ecc48739102140022890a0000000, 0xe1d8800220020000000000058f821200, 0xe0000001224c30ecc3ec1c03cde047bc, 0x2214c0070008c00e00000401f2308fbc, 0xffd804d604810046c8c37099db3b8000, 0x1ffdba0004c39e7d1a5f9af39fd1fcb1, 0x8034cf182ccd80090027eb2359e4703a]
theorem veto46_0 : veto 128 (rows46.getD 0 0) 5981911533008509843571913740582387712 = true := by decide +kernel
theorem veto46_1 : veto 128 (rows46.getD 1 0) 8796097216512 = true := by decide +kernel
theorem veto46_2 : veto 128 (rows46.getD 2 0) 10658939099997747754008190478501322752 = true := by decide +kernel
theorem veto46_3 : veto 128 (rows46.getD 3 0) 200409252520071041597162198667236919312 = true := by decide +kernel
theorem veto46_4 : veto 128 (rows46.getD 4 0) 34952880566671320544820885322400970263 = true := by decide +kernel
theorem veto46_5 : veto 128 (rows46.getD 5 0) 1230124296548354810266055747571 = true := by decide +kernel
theorem veto46_6 : veto 128 (rows46.getD 6 0) 8644200713799512722448871907513073664 = true := by decide +kernel
theorem veto46_7 : veto 128 (rows46.getD 7 0) 5537097821796907755134755853565960 = true := by decide +kernel
theorem veto46_8 : veto 128 (rows46.getD 8 0) 40575989681876582557569742012416 = true := by decide +kernel
theorem veto46_9 : veto 128 (rows46.getD 9 0) 6069404950004454528972031655994720256 = true := by decide +kernel
theorem veto46_10 : veto 128 (rows46.getD 10 0) 300200431489841124779384387686866489856 = true := by decide +kernel
theorem veto46_11 : veto 128 (rows46.getD 11 0) 297747071145663917782074032123249969084 = true := by decide +kernel
theorem veto46_12 : veto 128 (rows46.getD 12 0) 45301492571109453311047860446787833788 = true := by decide +kernel
theorem veto46_13 : veto 128 (rows46.getD 13 0) 340074773132456155793237611218269339648 = true := by decide +kernel
theorem veto46_14 : veto 128 (rows46.getD 14 0) 42523491504202411676493032149249817777 = true := by decide +kernel
theorem veto46_15 : veto 128 (rows46.getD 15 0) 170415383271242673860594670894909255738 = true := by decide +kernel

theorem served46 : Served high46 kept46 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto46_0
  · exact veto46_1
  · exact veto46_2
  · exact veto46_3
  · exact veto46_4
  · exact veto46_5
  · exact veto46_6
  · exact veto46_7
  · exact veto46_8
  · exact veto46_9
  · exact veto46_10
  · exact veto46_11
  · exact veto46_12
  · exact veto46_13
  · exact veto46_14
  · exact veto46_15

end T17.Maps.Walk
