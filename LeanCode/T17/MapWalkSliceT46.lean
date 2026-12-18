import T17.MapWalkDash
import T17.MapWalkSlice46

/-! Original block 46, with 423 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active46 : List ℕ := [0x80130059a000000000000000000000, 0x0, 0x80456458dcd8d532a4f984480048000, 0x86814b0420e0c0f8490f602a0206c800, 0x1a4aae100000000000000001e28ab611, 0xe86bef8183f17d70704f807f1, 0x600c000000000000f80280000000000, 0x100000000000018000d8c00000000, 0x200800000009029200800000, 0x410e0c0811910210002281080000000, 0x61480000000000000000000585821200, 0x600000012244306c43e80403c58040bc, 0x20040070000000e00000401f030843c, 0xe95804d60480004688c360014a3b0000, 0x1ef9ba0004c39e7d1a429af39a51d4a0, 0x8014c51824c980090005622351e4702a]
theorem clip46_0 : secondTest 128 (rows46.getD 0 0) 5981911533008509843571913740582387712 664999391412521323428010312373108736 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip46_1 : secondTest 128 (rows46.getD 1 0) 8796097216512 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip46_2 : secondTest 128 (rows46.getD 2 0) 10658939099997747754008190478501322752 10656342951568477387273651187305709568 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip46_3 : secondTest 128 (rows46.getD 3 0) 200409252520071041597162198667236919312 178787879237737874637828219131193116672 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip46_4 : secondTest 128 (rows46.getD 4 0) 34952880566671320544820885322400970263 34947688264861025558893408622173926929 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip46_5 : secondTest 128 (rows46.getD 5 0) 1230124296548354810266055747571 1150896134015643693276974286833 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip46_6 : secondTest 128 (rows46.getD 6 0) 8644200713799512722448871907513073664 7979262197353396359261176921981976576 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip46_7 : secondTest 128 (rows46.getD 7 0) 5537097821796907755134755853565960 5192296858534829357927648186073088 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip46_8 : secondTest 128 (rows46.getD 8 0) 40575989681876582557569742012416 9913191720842495333477908480 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip46_9 : secondTest 128 (rows46.getD 9 0) 6069404950004454528972031655994720256 5404547244388507025650265270003957760 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip46_10 : secondTest 128 (rows46.getD 10 0) 300200431489841124779384387686866489856 129308960964951347260923480606612001280 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip46_11 : secondTest 128 (rows46.getD 11 0) 297747071145663917782074032123249969084 127605887685185012273422045613964411068 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip46_12 : secondTest 128 (rows46.getD 12 0) 45301492571109453311047860446787833788 2659754620381603310819531337755558972 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip46_13 : secondTest 128 (rows46.getD 13 0) 340074773132456155793237611218269339648 310167143227294339722470633466905690112 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip46_14 : secondTest 128 (rows46.getD 14 0) 42523491504202411676493032149249817777 41173494320983356493066940329235698848 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip46_15 : secondTest 128 (rows46.getD 15 0) 170415383271242673860594670894909255738 170249026945192807077918515690928893994 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim46 : trimmed high46 kept46 active46 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip46_0
  · exact clip46_1
  · exact clip46_2
  · exact clip46_3
  · exact clip46_4
  · exact clip46_5
  · exact clip46_6
  · exact clip46_7
  · exact clip46_8
  · exact clip46_9
  · exact clip46_10
  · exact clip46_11
  · exact clip46_12
  · exact clip46_13
  · exact clip46_14
  · exact clip46_15

end T17.Maps.Walk
