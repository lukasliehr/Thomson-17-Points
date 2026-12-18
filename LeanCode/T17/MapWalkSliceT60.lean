import T17.MapWalkDash
import T17.MapWalkSlice60

/-! Original block 60, with 344 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active60 : List ℕ := [0x298378f22b14400160128080050a520, 0x1762790041021000717e3c0, 0x45082c02cc5c10808000000, 0x24000fbac07d06ebe0003e98fa020c00, 0xc0000000b0a20709e7059c3d801a2927, 0x3c000000c123926a5ec200a690800202, 0x1104000000000c0000c90028030000, 0x7000812088, 0x1000000, 0x80000000000000000000000000000000, 0x40044000000a0002c0008, 0x3a000000000000000000000000000000, 0x2000000000, 0x500016e100000164001ac00000018c0, 0x59e00000000008000000000016e02800, 0x632729c3fb1f99589f70cb643d00f410]
theorem clip60_0 : secondTest 128 (rows60.getD 0 0) 173757450831512703058122380077163915040 3448811986959357253521791933289112864 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip60_1 : secondTest 128 (rows60.getD 1 0) 1699936577564900805995652040 452325085452620101460681664 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip60_2 : secondTest 128 (rows60.getD 2 0) 83076761633156613305485951835834368 1335271557498382763306254336 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip60_3 : secondTest 128 (rows60.getD 3 0) 58486351165770538502402557669659790336 47852526880411524151235012050894851072 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip60_4 : secondTest 128 (rows60.getD 4 0) 255211775247859475738274303671090686375 255211775245369088548098217732193528103 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip60_5 : secondTest 128 (rows60.getD 5 0) 79935410196917303327997368670267377155 79753679806868563101123925383667778050 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip60_6 : secondTest 128 (rows60.getD 6 0) 88351443884107135180637681610850304 88350176233506897727864113624973312 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip60_7 : secondTest 128 (rows60.getD 7 0) 2130585395336 481044799624 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip60_8 : secondTest 128 (rows60.getD 8 0) 649037107316853453566312057929728 16777216 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip60_9 : secondTest 128 (rows60.getD 9 0) 170141183460469231731687303715884105728 170141183460469231731687303715884105728 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip60_10 : secondTest 128 (rows60.getD 10 0) 5139193723645900456984584 4836957657056216145985544 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip60_11 : secondTest 128 (rows60.getD 11 0) 77095223755525120665314297643679088640 77095223755525120628420809496259985408 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip60_12 : secondTest 128 (rows60.getD 12 0) 137476702208 137438953472 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip60_13 : secondTest 128 (rows60.getD 13 0) 7435398103881113952385347679883894464 6646168981383820152848641869098260672 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip60_14 : secondTest 128 (rows60.getD 14 0) 119464366121169654089922269304187792384 119464366121169351856161522500241467392 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip60_15 : secondTest 128 (rows60.getD 15 0) 131798621988600938239882704493096268816 131796918266193908017462730480263689232 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim60 : trimmed high60 kept60 active60 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip60_0
  · exact clip60_1
  · exact clip60_2
  · exact clip60_3
  · exact clip60_4
  · exact clip60_5
  · exact clip60_6
  · exact clip60_7
  · exact clip60_8
  · exact clip60_9
  · exact clip60_10
  · exact clip60_11
  · exact clip60_12
  · exact clip60_13
  · exact clip60_14
  · exact clip60_15

end T17.Maps.Walk
