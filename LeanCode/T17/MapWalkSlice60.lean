import T17.MapWalkBlocks
/-! Original block 60, with 453 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept60 : List ℕ := [0x82b877bf3abf44001641683800f8a720, 0x57e2792863021c00717e3c8, 0x1000002670a2e82cc5c10808000800, 0x2c000fbec77d8eebe401befafa064c00, 0xc0000000b8ae0709ff95bc3dc01a29a7, 0x3c230000c12396eadeca48a69a800603, 0x1104100000000c8000c9082c130000, 0x1f010c92088, 0x2000000000000000000001000000, 0x80000000000000000000000000000000, 0x44044400000a2002c0008, 0x3a000000000000020000000000000000, 0x2002400000, 0x598016e100000164001ec0000001ec0, 0x59e00000000048002000002016e02c00, 0x63277dc3fb1fddd89f71cf643d40f410]
theorem veto60_0 : veto 128 (rows60.getD 0 0) 173757450831512703058122380077163915040 = true := by decide +kernel
theorem veto60_1 : veto 128 (rows60.getD 1 0) 1699936577564900805995652040 = true := by decide +kernel
theorem veto60_2 : veto 128 (rows60.getD 2 0) 83076761633156613305485951835834368 = true := by decide +kernel
theorem veto60_3 : veto 128 (rows60.getD 3 0) 58486351165770538502402557669659790336 = true := by decide +kernel
theorem veto60_4 : veto 128 (rows60.getD 4 0) 255211775247859475738274303671090686375 = true := by decide +kernel
theorem veto60_5 : veto 128 (rows60.getD 5 0) 79935410196917303327997368670267377155 = true := by decide +kernel
theorem veto60_6 : veto 128 (rows60.getD 6 0) 88351443884107135180637681610850304 = true := by decide +kernel
theorem veto60_7 : veto 128 (rows60.getD 7 0) 2130585395336 = true := by decide +kernel
theorem veto60_8 : veto 128 (rows60.getD 8 0) 649037107316853453566312057929728 = true := by decide +kernel
theorem veto60_9 : veto 128 (rows60.getD 9 0) 170141183460469231731687303715884105728 = true := by decide +kernel
theorem veto60_10 : veto 128 (rows60.getD 10 0) 5139193723645900456984584 = true := by decide +kernel
theorem veto60_11 : veto 128 (rows60.getD 11 0) 77095223755525120665314297643679088640 = true := by decide +kernel
theorem veto60_12 : veto 128 (rows60.getD 12 0) 137476702208 = true := by decide +kernel
theorem veto60_13 : veto 128 (rows60.getD 13 0) 7435398103881113952385347679883894464 = true := by decide +kernel
theorem veto60_14 : veto 128 (rows60.getD 14 0) 119464366121169654089922269304187792384 = true := by decide +kernel
theorem veto60_15 : veto 128 (rows60.getD 15 0) 131798621988600938239882704493096268816 = true := by decide +kernel

theorem served60 : Served high60 kept60 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto60_0
  · exact veto60_1
  · exact veto60_2
  · exact veto60_3
  · exact veto60_4
  · exact veto60_5
  · exact veto60_6
  · exact veto60_7
  · exact veto60_8
  · exact veto60_9
  · exact veto60_10
  · exact veto60_11
  · exact veto60_12
  · exact veto60_13
  · exact veto60_14
  · exact veto60_15

end T17.Maps.Walk
