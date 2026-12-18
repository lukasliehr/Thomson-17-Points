import T17.MapWalkBlocks
/-! Original block 14, with 390 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept14 : List ℕ := [0xbc228800000000000000000000, 0x4100001f18a202f08a200000000000, 0x7100000000a863880bc6388050114000, 0x17842114084402f98e217cc, 0x0, 0x1231c4000000000000000000000000, 0x2d18a2005e31c601f61100000000, 0x5e33903800000584720178cee00000, 0xc0023a00180000000, 0x60000001001001, 0x8c70019ed80000000000000000000000, 0xc0047b0bee60399c00b19d8063160014, 0x87f97db016e1773fc0fe07ad6fddfe06, 0xdb000000000000007a21f8bf02c04cf7, 0x1f003c02ceb4e0d644f, 0x20000000000000000000000000000000]
theorem veto14_0 : veto 128 (rows14.getD 0 0) 14905581456927088789490665259008 = true := by decide +kernel
theorem veto14_1 : veto 128 (rows14.getD 1 0) 337499305428578397583344822265053184 = true := by decide +kernel
theorem veto14_2 : veto 128 (rows14.getD 2 0) 150202763523899063199712881335960944640 = true := by decide +kernel
theorem veto14_3 : veto 128 (rows14.getD 3 0) 454868102606530507861792716 = true := by decide +kernel
theorem veto14_4 : veto 128 (rows14.getD 4 0) 0 = true := by decide +kernel
theorem veto14_5 : veto 128 (rows14.getD 5 0) 94470710244058624974490683853242368 = true := by decide +kernel
theorem veto14_6 : veto 128 (rows14.getD 6 0) 914660045081079178886010556645376 = true := by decide +kernel
theorem veto14_7 : veto 128 (rows14.getD 7 0) 489121733778622738110837830956613632 = true := by decide +kernel
theorem veto14_8 : veto 128 (rows14.getD 8 0) 221370956437002387456 = true := by decide +kernel
theorem veto14_9 : veto 128 (rows14.getD 9 0) 27021597781004289 = true := by decide +kernel
theorem veto14_10 : veto 128 (rows14.getD 10 0) 186673489525352165927774702599869038592 = true := by decide +kernel
theorem veto14_11 : veto 128 (rows14.getD 11 0) 255235040059802784989209660671393136660 = true := by decide +kernel
theorem veto14_12 : veto 128 (rows14.getD 12 0) 180741210601177115553990238942558813702 = true := by decide +kernel
theorem veto14_13 : veto 128 (rows14.getD 13 0) 291100931076896576174734334847522721015 = true := by decide +kernel
theorem veto14_14 : veto 128 (rows14.getD 14 0) 9149855325926718268495 = true := by decide +kernel
theorem veto14_15 : veto 128 (rows14.getD 15 0) 42535295865117307932921825928971026432 = true := by decide +kernel

theorem served14 : Served high14 kept14 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto14_0
  · exact veto14_1
  · exact veto14_2
  · exact veto14_3
  · exact veto14_4
  · exact veto14_5
  · exact veto14_6
  · exact veto14_7
  · exact veto14_8
  · exact veto14_9
  · exact veto14_10
  · exact veto14_11
  · exact veto14_12
  · exact veto14_13
  · exact veto14_14
  · exact veto14_15

end T17.Maps.Walk
