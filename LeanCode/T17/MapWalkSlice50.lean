import T17.MapWalkBlocks
/-! Original block 50, with 478 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept50 : List ℕ := [0x80000000100000000000, 0xc0000019c00f0360c200000001800030, 0xfe210801f80007c003043bf, 0x80000000080083000000200000000000, 0x7920001049b8100000000120600000c0, 0xd51a8000ac0800, 0xf883403f7a0000d301007c200200, 0x3ff1e1e0000400000100000000033a0, 0x30002a8e1e0023608880007febc, 0x4040f80003f76018c00424600008003e, 0x38005ff1c803b703b780400000000200, 0xf500b606000000000000002001, 0x36c79c17dfe7741bd8005fdfc1fe00, 0xe0000000001c1162db7c694d66712500, 0xa4a40b700b601d806e600fc000000031, 0x2c003f0010c000033798b7f7bfdf3e61]
theorem veto50_0 : veto 128 (rows50.getD 0 0) 604462909824906773397504 = true := by decide +kernel
theorem veto50_1 : veto 128 (rows50.getD 1 0) 255211777230847182179097920973639254064 = true := by decide +kernel
theorem veto50_2 : veto 128 (rows50.getD 2 0) 4915570303869864318275175359 = true := by decide +kernel
theorem veto50_3 : veto 128 (rows50.getD 3 0) 170141183462945730440267355373577437184 = true := by decide +kernel
theorem veto50_4 : veto 128 (rows50.getD 4 0) 161002742279913458959334040611099508928 = true := by decide +kernel
theorem veto50_5 : veto 128 (rows50.getD 5 0) 59983307108780032 = true := by decide +kernel
theorem veto50_6 : veto 128 (rows50.getD 6 0) 5040436354774066865472127365022208 = true := by decide +kernel
theorem veto50_7 : veto 128 (rows50.getD 7 0) 5312330535414415873488951225570309024 = true := by decide +kernel
theorem veto50_8 : veto 128 (rows50.getD 8 0) 60848051947177037862078694031036 = true := by decide +kernel
theorem veto50_9 : veto 128 (rows50.getD 9 0) 85407928767990063958984028358552584254 = true := by decide +kernel
theorem veto50_10 : veto 128 (rows50.getD 10 0) 74438713748756294732365924282050544128 = true := by decide +kernel
theorem veto50_11 : veto 128 (rows50.getD 11 0) 19411119868828131470145935646721 = true := by decide +kernel
theorem veto50_12 : veto 128 (rows50.getD 12 0) 284432596854198291742885268391329280 = true := by decide +kernel
theorem veto50_13 : veto 128 (rows50.getD 13 0) 297747071055855087557228750899764077824 = true := by decide +kernel
theorem veto50_14 : veto 128 (rows50.getD 14 0) 218845159977106287957766252251177812017 = true := by decide +kernel
theorem veto50_15 : veto 128 (rows50.getD 15 0) 58487309611525202436858135594684857953 = true := by decide +kernel

theorem served50 : Served high50 kept50 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto50_0
  · exact veto50_1
  · exact veto50_2
  · exact veto50_3
  · exact veto50_4
  · exact veto50_5
  · exact veto50_6
  · exact veto50_7
  · exact veto50_8
  · exact veto50_9
  · exact veto50_10
  · exact veto50_11
  · exact veto50_12
  · exact veto50_13
  · exact veto50_14
  · exact veto50_15

end T17.Maps.Walk
