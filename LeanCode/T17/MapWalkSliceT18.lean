import T17.MapWalkDash
import T17.MapWalkSlice18

/-! Original block 18, with 434 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active18 : List ℕ := [0xfc3a006640b6e0fb1080a00518821000, 0x47dc3c0f182e379cff038dee3ee29407, 0x238005fc718, 0x9b702c813883ff01bc23db81db81d000, 0x2fe8f9e907d81e01f98ce07d41ff11e1, 0xa0004030000000000000001d076100, 0x4738c622100800142188000c00000ce2, 0x40017b3c3333fc26385e53afd878122a, 0xc66d56deebbdc783f3b7a120801, 0x0, 0x0, 0x0, 0x0, 0x42100100184004000000000000, 0x2108610108420804211000000000000, 0x210840000000000000]
theorem clip18_0 : secondTest 128 (rows18.getD 0 0) 335266616297746545294816187640655523840 335266616256894523998326580974404636672 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip18_1 : secondTest 128 (rows18.getD 1 0) 95518711190089798018288151123706680327 95518711150088859318276386090175861767 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip18_2 : secondTest 128 (rows18.getD 2 0) 22188914635403611387115390101402 2439547701016 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip18_3 : secondTest 128 (rows18.getD 3 0) 206613124376717403468426934131823333376 206612779258764120075905349936360837120 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip18_4 : secondTest 128 (rows18.getD 4 0) 63787244675328546673037569405862515169 63683397455651965879033628929508184545 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip18_5 : secondTest 128 (rows18.getD 5 0) 170977158483871598001267758914578407680 830772582823253804907048698764550400 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip18_6 : secondTest 128 (rows18.getD 6 0) 307351810099908317731311122281618554082 94669974940627457774148929669398793442 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip18_7 : secondTest 128 (rows18.getD 7 0) 85078283533010734525346742558965372474 85078283533010732163875261951898030634 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip18_8 : secondTest 128 (rows18.getD 8 0) 251536241027672321624599570880513 251536241027669942598096399763457 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip18_9 : secondTest 128 (rows18.getD 9 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip18_10 : secondTest 128 (rows18.getD 10 0) 40564819207303484963082578427904 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip18_11 : secondTest 128 (rows18.getD 11 0) 536870912 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip18_12 : secondTest 128 (rows18.getD 12 0) 2475880078570760549798248448 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip18_13 : secondTest 128 (rows18.getD 13 0) 5550924350263127480444152446976 5234011695471742086590035394560 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip18_14 : secondTest 128 (rows18.getD 14 0) 2910407892041965978580468933523931136 2744251856955370386932244185438224384 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip18_15 : secondTest 128 (rows18.getD 15 0) 609337029583228108800 609337029583228108800 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim18 : trimmed high18 kept18 active18 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip18_0
  · exact clip18_1
  · exact clip18_2
  · exact clip18_3
  · exact clip18_4
  · exact clip18_5
  · exact clip18_6
  · exact clip18_7
  · exact clip18_8
  · exact clip18_9
  · exact clip18_10
  · exact clip18_11
  · exact clip18_12
  · exact clip18_13
  · exact clip18_14
  · exact clip18_15

end T17.Maps.Walk
