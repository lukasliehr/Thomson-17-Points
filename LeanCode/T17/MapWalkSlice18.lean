import T17.MapWalkBlocks
/-! Original block 18, with 536 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept18 : List ℕ := [0xfc3a0066c4b6e0fb1180a00538ce3000, 0x47dc3c0f996e37dcff2badee3ef29407, 0x118104000000000033c045fe79a, 0x9b703d8538c3ff01fc23df89db81d000, 0x2ffcf9f937d81ec1f99ce07dd1ff91e1, 0x80a100c038210040000000001d07e100, 0xe739ce32300c0014719c018e00413ce2, 0x40017b3c3333fca63c5e5bafd878163a, 0xc66d56deebbfd7c3f3b7ad31801, 0x0, 0x200000000000200000000000000, 0x20000000, 0x80000000000000000000000, 0x4610010118e604000000000000, 0x2308630118670804631040000000000, 0x210840000000000000]
theorem veto18_0 : veto 128 (rows18.getD 0 0) 335266616297746545294816187640655523840 = true := by decide +kernel
theorem veto18_1 : veto 128 (rows18.getD 1 0) 95518711190089798018288151123706680327 = true := by decide +kernel
theorem veto18_2 : veto 128 (rows18.getD 2 0) 22188914635403611387115390101402 = true := by decide +kernel
theorem veto18_3 : veto 128 (rows18.getD 3 0) 206613124376717403468426934131823333376 = true := by decide +kernel
theorem veto18_4 : veto 128 (rows18.getD 4 0) 63787244675328546673037569405862515169 = true := by decide +kernel
theorem veto18_5 : veto 128 (rows18.getD 5 0) 170977158483871598001267758914578407680 = true := by decide +kernel
theorem veto18_6 : veto 128 (rows18.getD 6 0) 307351810099908317731311122281618554082 = true := by decide +kernel
theorem veto18_7 : veto 128 (rows18.getD 7 0) 85078283533010734525346742558965372474 = true := by decide +kernel
theorem veto18_8 : veto 128 (rows18.getD 8 0) 251536241027672321624599570880513 = true := by decide +kernel
theorem veto18_9 : veto 128 (rows18.getD 9 0) 0 = true := by decide +kernel
theorem veto18_10 : veto 128 (rows18.getD 10 0) 40564819207303484963082578427904 = true := by decide +kernel
theorem veto18_11 : veto 128 (rows18.getD 11 0) 536870912 = true := by decide +kernel
theorem veto18_12 : veto 128 (rows18.getD 12 0) 2475880078570760549798248448 = true := by decide +kernel
theorem veto18_13 : veto 128 (rows18.getD 13 0) 5550924350263127480444152446976 = true := by decide +kernel
theorem veto18_14 : veto 128 (rows18.getD 14 0) 2910407892041965978580468933523931136 = true := by decide +kernel
theorem veto18_15 : veto 128 (rows18.getD 15 0) 609337029583228108800 = true := by decide +kernel

theorem served18 : Served high18 kept18 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto18_0
  · exact veto18_1
  · exact veto18_2
  · exact veto18_3
  · exact veto18_4
  · exact veto18_5
  · exact veto18_6
  · exact veto18_7
  · exact veto18_8
  · exact veto18_9
  · exact veto18_10
  · exact veto18_11
  · exact veto18_12
  · exact veto18_13
  · exact veto18_14
  · exact veto18_15

end T17.Maps.Walk
