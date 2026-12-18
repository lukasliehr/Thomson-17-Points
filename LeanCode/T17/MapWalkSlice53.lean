import T17.MapWalkBlocks
/-! Original block 53, with 617 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept53 : List ℕ := [0x3a1890eef6a64a400410800001943b36, 0x38fc52c00000002ca98000121023d5, 0x1008e3d0d4897e607d28450202a7804, 0x3d84008fb838987ee7d82f00e691fc8, 0x108390d37de3ab57a8bdff0fb3a2a21, 0xc32f70001b821000000380000000000, 0x54009826c7b28c0107ba, 0x3cba18c8002619c80ce3305d80000000, 0x80b9af7296df7f63f800712d6f8fbf47, 0x7a3737378f86614eb400676119d, 0x53a4b7bb172ec224c1ccf373cf0c6200, 0x329f9f1bf875c000114, 0x500020001200000000003fe0000000, 0x844066000c1220000000020ba, 0x0, 0x1001bf718000000000438001c7030700]
theorem veto53_0 : veto 128 (rows53.getD 0 0) 77222778479749905465070080209555045174 = true := by decide +kernel
theorem veto53_1 : veto 128 (rows53.getD 1 0) 295886347428518626736722514046624725 = true := by decide +kernel
theorem veto53_2 : veto 128 (rows53.getD 2 0) 1332112934977612887572048622815705092 = true := by decide +kernel
theorem veto53_3 : veto 128 (rows53.getD 3 0) 5110518894677960426726609245037993928 = true := by decide +kernel
theorem veto53_4 : veto 128 (rows53.getD 4 0) 1371923515257049641658112698297756193 = true := by decide +kernel
theorem veto53_5 : veto 128 (rows53.getD 5 0) 16215360548049917017591357618706710528 = true := by decide +kernel
theorem veto53_6 : veto 128 (rows53.getD 6 0) 396689748230962744985530 = true := by decide +kernel
theorem veto53_7 : veto 128 (rows53.getD 7 0) 80719949586291481736677670894862073856 = true := by decide +kernel
theorem veto53_8 : veto 128 (rows53.getD 8 0) 171105316879682284027041340088004886343 = true := by decide +kernel
theorem veto53_9 : veto 128 (rows53.getD 9 0) 154926788089251616598025880080797 = true := by decide +kernel
theorem veto53_10 : veto 128 (rows53.getD 10 0) 111181186838746270235952176851676062208 = true := by decide +kernel
theorem veto53_11 : veto 128 (rows53.getD 11 0) 14941426342603943575828 = true := by decide +kernel
theorem veto53_12 : veto 128 (rows53.getD 12 0) 415386284005747331494306299229765632 = true := by decide +kernel
theorem veto53_13 : veto 128 (rows53.getD 13 0) 654877987697982894481153728698 = true := by decide +kernel
theorem veto53_14 : veto 128 (rows53.getD 14 0) 0 = true := by decide +kernel
theorem veto53_15 : veto 128 (rows53.getD 15 0) 21276723162047931632161733821610526464 = true := by decide +kernel

theorem served53 : Served high53 kept53 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto53_0
  · exact veto53_1
  · exact veto53_2
  · exact veto53_3
  · exact veto53_4
  · exact veto53_5
  · exact veto53_6
  · exact veto53_7
  · exact veto53_8
  · exact veto53_9
  · exact veto53_10
  · exact veto53_11
  · exact veto53_12
  · exact veto53_13
  · exact veto53_14
  · exact veto53_15

end T17.Maps.Walk
