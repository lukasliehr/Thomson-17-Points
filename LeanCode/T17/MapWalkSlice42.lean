import T17.MapWalkBlocks
/-! Original block 42, with 354 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept42 : List ℕ := [0x9980461008c8800011b88019b9817db0, 0xd1bb3b9a09cec4007d87c57f3f81d200, 0xe54006688000000000000000014246b3, 0x200013000000000003400000020005, 0xe05d91fd9b35e73c2040800c02000000, 0x5dae8247a5d8bf7e5d, 0x80d7ff035f0400000000000000000000, 0x40030d461f00006048ffe157, 0x800a4000030000980000000000000000, 0x800000280f283ee00100000046401ff, 0x0, 0x4000400000000, 0x130000000000000000000000000000, 0x1802106a0000000000000000005000, 0x80000000000000000000000000000000, 0x2965ce0207a800000000]
theorem veto42_0 : veto 128 (rows42.getD 0 0) 204037918392025712042573866598987300272 = true := by decide +kernel
theorem veto42_1 : veto 128 (rows42.getD 1 0) 278780819497932402248802657911638708736 = true := by decide +kernel
theorem veto42_2 : veto 128 (rows42.getD 2 0) 304725648007492568513843590778140640947 = true := by decide +kernel
theorem veto42_3 : veto 128 (rows42.getD 3 0) 166155004808202255136304953544540165 = true := by decide +kernel
theorem veto42_4 : veto 128 (rows42.getD 4 0) 298232915705817881667529247685473206272 = true := by decide +kernel
theorem veto42_5 : veto 128 (rows42.getD 5 0) 1728121890742191750749 = true := by decide +kernel
theorem veto42_6 : veto 128 (rows42.getD 6 0) 171262699566593550026878719801929236480 = true := by decide +kernel
theorem veto42_7 : veto 128 (rows42.getD 7 0) 19810730090295076579683852631 = true := by decide +kernel
theorem veto42_8 : veto 128 (rows42.getD 8 0) 170194404504197671548248875713284800512 = true := by decide +kernel
theorem veto42_9 : veto 128 (rows42.getD 9 0) 10633824164642916337576889792478839295 = true := by decide +kernel
theorem veto42_10 : veto 128 (rows42.getD 10 0) 0 = true := by decide +kernel
theorem veto42_11 : veto 128 (rows42.getD 11 0) 1125917086711808 = true := by decide +kernel
theorem veto42_12 : veto 128 (rows42.getD 12 0) 98653640312161724942079430255181824 = true := by decide +kernel
theorem veto42_13 : veto 128 (rows42.getD 13 0) 124656989880054435717558587933872128 = true := by decide +kernel
theorem veto42_14 : veto 128 (rows42.getD 14 0) 170141183460469231731687303715884105728 = true := by decide +kernel
theorem veto42_15 : veto 128 (rows42.getD 15 0) 195494991384840020951040 = true := by decide +kernel

theorem served42 : Served high42 kept42 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto42_0
  · exact veto42_1
  · exact veto42_2
  · exact veto42_3
  · exact veto42_4
  · exact veto42_5
  · exact veto42_6
  · exact veto42_7
  · exact veto42_8
  · exact veto42_9
  · exact veto42_10
  · exact veto42_11
  · exact veto42_12
  · exact veto42_13
  · exact veto42_14
  · exact veto42_15

end T17.Maps.Walk
