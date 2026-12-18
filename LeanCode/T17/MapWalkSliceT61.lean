import T17.MapWalkDash
import T17.MapWalkSlice61

/-! Original block 61, with 241 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active61 : List ℕ := [0x1505c002401000703000000400097e36, 0x44062100500000000080010e208c7080, 0xaa0300000000316008a008880006d01, 0x400400100600423840606c0c0120cc08, 0x684010e2c0100003a43214a98281010, 0x100008e2c40469a830e, 0x0, 0x800002000000, 0x50000000000000000000000000000000, 0x1600000000, 0x804000000000, 0x0, 0x56c00080010000000000000000000000, 0x180e000858a001860bac0100, 0x1900000000000000081000008000000, 0xfe5a3efb6770400c68280790]
theorem clip61_0 : secondTest 128 (rows61.getD 0 0) 27943806176059758827201163443225591350 27943643796702519129546693058520251958 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip61_1 : secondTest 128 (rows61.getD 1 0) 90460905778488695541349093283124376704 90419326838801209614097688791519883392 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip61_2 : secondTest 128 (rows61.getD 2 0) 19440932994015403383831410742690606369 14124021010875721002749961847135300865 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip61_3 : secondTest 128 (rows61.getD 3 0) 85091686705885130224724517348104522888 85091362187176578177359609691635764232 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip61_4 : secondTest 128 (rows61.getD 4 0) 178801956025747095685440047237862789137 8660772565258520697917051668974276624 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip61_5 : secondTest 128 (rows61.getD 5 0) 4722550616174423429918 4722406500970912187150 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip61_6 : secondTest 128 (rows61.getD 6 0) 21267688497377861269801763608845090816 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip61_7 : secondTest 128 (rows61.getD 7 0) 48195558980710880339377407394048 140737521909760 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip61_8 : secondTest 128 (rows61.getD 8 0) 106338239662793269832304564822427566080 106338239662793269832304564822427566080 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip61_9 : secondTest 128 (rows61.getD 9 0) 576460846792835072 94489280512 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip61_10 : secondTest 128 (rows61.getD 10 0) 576601902108639232 141012366262272 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip61_11 : secondTest 128 (rows61.getD 11 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip61_12 : secondTest 128 (rows61.getD 12 0) 115310538776479544532994227174887129088 115310538775855738810061819521670316032 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip61_13 : secondTest 128 (rows61.getD 13 0) 20769194879923087553879603631882528 7444565351146944994361475328 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip61_14 : secondTest 128 (rows61.getD 14 0) 2411253984558465255545849124466196480 2076918743413931051448508803817930752 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip61_15 : secondTest 128 (rows61.getD 15 0) 78718293242695192306248060848 78718293242695192306248058768 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim61 : trimmed high61 kept61 active61 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip61_0
  · exact clip61_1
  · exact clip61_2
  · exact clip61_3
  · exact clip61_4
  · exact clip61_5
  · exact clip61_6
  · exact clip61_7
  · exact clip61_8
  · exact clip61_9
  · exact clip61_10
  · exact clip61_11
  · exact clip61_12
  · exact clip61_13
  · exact clip61_14
  · exact clip61_15

end T17.Maps.Walk
