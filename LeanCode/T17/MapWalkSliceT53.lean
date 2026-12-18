import T17.MapWalkDash
import T17.MapWalkSlice53

/-! Original block 53, with 483 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active53 : List ℕ := [0x3a0880ea74244a400410800001943b26, 0x38d452c00000002889000000100345, 0x8a2c0d48916207d2840020283800, 0x2500008fb838887ec1d82800a281ec8, 0x1081109331a38b5028bdfe0fb282201, 0xc30f60001a820000000000000000000, 0x50000806c7b20c010738, 0x3c1a0080002619880ce3305d80000000, 0x80998f7286de3763c000012d0e0f3f47, 0x622633368f86614e3000676119d, 0x43a4b7bb170ec220c1ccd373cf0c4000, 0x328f971bf871c000110, 0x500020001000000000003fe0000000, 0x440260008020000000002018, 0x0, 0x13f708000000000430000c7020700]
theorem clip53_0 : secondTest 128 (rows53.getD 0 0) 77222778479749905465070080209555045174 77139376854156828105904698011157805862 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip53_1 : secondTest 128 (rows53.getD 1 0) 295886347428518626736722514046624725 295075051044372559622386310798377797 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip53_2 : secondTest 128 (rows53.getD 2 0) 1332112934977612887572048622815705092 2802462675488896323691392153434112 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip53_3 : secondTest 128 (rows53.getD 3 0) 5110518894677960426726609245037993928 3073840451917669566897901923308412616 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip53_4 : secondTest 128 (rows53.getD 4 0) 1371923515257049641658112698297756193 1371111900485354564474079748366541313 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip53_5 : secondTest 128 (rows53.getD 5 0) 16215360548049917017591357618706710528 16204955671903896175183494169705316352 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip53_6 : secondTest 128 (rows53.getD 6 0) 396689748230962744985530 377789896998741300283192 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip53_7 : secondTest 128 (rows53.getD 7 0) 80719949586291481736677670894862073856 79888689606667719468398689295580266496 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip53_8 : secondTest 128 (rows53.getD 8 0) 171105316879682284027041340088004886343 170938514338148543592091547137140014919 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip53_9 : secondTest 128 (rows53.getD 9 0) 154926788089251616598025880080797 124418916314292386032159387160989 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip53_10 : secondTest 128 (rows53.getD 10 0) 111181186838746270235952176851676062208 89913538906148930569476584274389647360 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip53_11 : secondTest 128 (rows53.getD 11 0) 14941426342603943575828 14922943569732141318416 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip53_12 : secondTest 128 (rows53.getD 12 0) 415386284005747331494306299229765632 415386284003329479855077040880353280 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip53_13 : secondTest 128 (rows53.getD 13 0) 654877987697982894481153728698 21047851875905428653684563992 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip53_14 : secondTest 128 (rows53.getD 14 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip53_15 : secondTest 128 (rows53.getD 15 0) 21276723162047931632161733821610526464 6479001831847737622077273633064704 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim53 : trimmed high53 kept53 active53 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip53_0
  · exact clip53_1
  · exact clip53_2
  · exact clip53_3
  · exact clip53_4
  · exact clip53_5
  · exact clip53_6
  · exact clip53_7
  · exact clip53_8
  · exact clip53_9
  · exact clip53_10
  · exact clip53_11
  · exact clip53_12
  · exact clip53_13
  · exact clip53_14
  · exact clip53_15

end T17.Maps.Walk
