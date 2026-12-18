import T17.MapWalkDash
import T17.MapWalkSlice42

/-! Original block 42, with 262 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active42 : List ℕ := [0x9980421008c8800000a00011a8807d10, 0xc1a9338a09cec4004d84c47b1d81d200, 0xe5400668000000000000000000004432, 0x200001000000000003000000000001, 0xe05d11fd9b25e73c0040800c00000000, 0x1c060007a158bf761d, 0x80d783015f0400000000000000000000, 0x400000421700002048ffe153, 0x800a4000030000980000000000000000, 0x800000280f0036c00000000002401fb, 0x0, 0x4000400000000, 0x0, 0x10420000000000000000005000, 0x0, 0x924ce00042800000000]
theorem clip42_0 : secondTest 128 (rows42.getD 0 0) 204037918392025712042573866598987300272 204037837262387297434660295539762953488 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip42_1 : secondTest 128 (rows42.getD 1 0) 278780819497932402248802657911638708736 257419546694992691939975792882501145088 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip42_2 : secondTest 128 (rows42.getD 2 0) 304725648007492568513843590778140640947 304725647967878487256711421981347562546 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip42_3 : secondTest 128 (rows42.getD 3 0) 166155004808202255136304953544540165 166153578701276998378157901009125377 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip42_4 : secondTest 128 (rows42.getD 4 0) 298232915705817881667529247685473206272 298230319557369271438295305361266049024 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip42_5 : secondTest 128 (rows42.getD 5 0) 1728121890742191750749 516941188017655084573 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip42_6 : secondTest 128 (rows42.getD 6 0) 171262699566593550026878719801929236480 171260184389346372191217475155681869824 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip42_7 : secondTest 128 (rows42.getD 7 0) 19810730090295076579683852631 19807041847708518064752419155 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip42_8 : secondTest 128 (rows42.getD 8 0) 170194404504197671548248875713284800512 170194404504197671548248875713284800512 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip42_9 : secondTest 128 (rows42.getD 9 0) 10633824164642916337576889792478839295 10633824164639891624946620037601690107 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip42_10 : secondTest 128 (rows42.getD 10 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip42_11 : secondTest 128 (rows42.getD 11 0) 1125917086711808 1125917086711808 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip42_12 : secondTest 128 (rows42.getD 12 0) 98653640312161724942079430255181824 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip42_13 : secondTest 128 (rows42.getD 13 0) 124656989880054435717558587933872128 1288076610876438176032538775552 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip42_14 : secondTest 128 (rows42.getD 14 0) 170141183460469231731687303715884105728 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip42_15 : secondTest 128 (rows42.getD 15 0) 195494991384840020951040 43180225001422009139200 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim42 : trimmed high42 kept42 active42 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip42_0
  · exact clip42_1
  · exact clip42_2
  · exact clip42_3
  · exact clip42_4
  · exact clip42_5
  · exact clip42_6
  · exact clip42_7
  · exact clip42_8
  · exact clip42_9
  · exact clip42_10
  · exact clip42_11
  · exact clip42_12
  · exact clip42_13
  · exact clip42_14
  · exact clip42_15

end T17.Maps.Walk
