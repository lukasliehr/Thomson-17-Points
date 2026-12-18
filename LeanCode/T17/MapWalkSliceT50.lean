import T17.MapWalkDash
import T17.MapWalkSlice50

/-! Original block 50, with 367 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active50 : List ℕ := [0x80000000000000000000, 0xc0000009c00f02404200000001800030, 0x7c010001d00007c003041be, 0x80003000000000000000000, 0x780000000130100000000120600000c0, 0xd51a0000840000, 0xe883403d5a0000d0000070200200, 0x3fd1e080000000000000000000033a0, 0x3000020c0e0003408080007f2b4, 0x40f00003b74010c00400400000003e, 0x18005ff000033703b780400000000200, 0xb100b606000000000000000000, 0x36c79c179fe7741bd80056dfc1dc00, 0xc000000000181060d36c410804612500, 0xa0a4013000600d806e600ec000000001, 0x4003f00008000023698b7f7bfdf3061]
theorem clip50_0 : secondTest 128 (rows50.getD 0 0) 604462909824906773397504 604462909807314587353088 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip50_1 : secondTest 128 (rows50.getD 1 0) 255211777230847182179097920973639254064 255211775963196576628982854211730407472 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip50_2 : secondTest 128 (rows50.getD 2 0) 4915570303869864318275175359 2398584386068820956619489726 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip50_3 : secondTest 128 (rows50.getD 3 0) 170141183462945730440267355373577437184 2475894245670209158733889536 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip50_4 : secondTest 128 (rows50.getD 4 0) 161002742279913458959334040611099508928 159507359494557493755483421655636639936 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip50_5 : secondTest 128 (rows50.getD 5 0) 59983307108780032 59982757350342656 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip50_6 : secondTest 128 (rows50.getD 6 0) 5040436354774066865472127365022208 4715917798546672771162359705108992 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip50_7 : secondTest 128 (rows50.getD 7 0) 5312330535414415873488951225570309024 5301944198677468672957055918023914400 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip50_8 : secondTest 128 (rows50.getD 8 0) 60848051947177037862078694031036 60847268407407688968987407282868 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip50_9 : secondTest 128 (rows50.getD 9 0) 85407928767990063958984028358552584254 337174778401096364020204517237719102 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip50_10 : secondTest 128 (rows50.getD 10 0) 74438713748756294732365924282050544128 31903417742513217858000939699992003072 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip50_11 : secondTest 128 (rows50.getD 11 0) 19411119868828131470145935646721 14023604817858156513784947015680 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip50_12 : secondTest 128 (rows50.getD 12 0) 284432596854198291742885268391329280 284432596776827039287548962555419648 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip50_13 : secondTest 128 (rows50.getD 13 0) 297747071055855087557228750899764077824 255211775190732939161187486806636045568 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip50_14 : secondTest 128 (rows50.getD 14 0) 218845159977106287957766252251177812017 213528040095863776370630655780923113473 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip50_15 : secondTest 128 (rows50.getD 15 0) 58487309611525202436858135594684857953 5318189775099436092590194148945899617 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim50 : trimmed high50 kept50 active50 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip50_0
  · exact clip50_1
  · exact clip50_2
  · exact clip50_3
  · exact clip50_4
  · exact clip50_5
  · exact clip50_6
  · exact clip50_7
  · exact clip50_8
  · exact clip50_9
  · exact clip50_10
  · exact clip50_11
  · exact clip50_12
  · exact clip50_13
  · exact clip50_14
  · exact clip50_15

end T17.Maps.Walk
