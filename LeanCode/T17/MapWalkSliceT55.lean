import T17.MapWalkDash
import T17.MapWalkSlice55

/-! Original block 55, with 259 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active55 : List ℕ := [0x2000000020000000100000080008, 0x2000201800000032020200000002, 0x8000000000, 0x26740800200d006800000000000, 0x2000000000000033083000000820, 0x1da5f8004000008640080040, 0xc800000015184c000000000000003020, 0x83440411e15000f810000000000054, 0x4c0000000000000048000000000, 0x22041c0c0b04000000400c270228000, 0x6003c00a01c1900001e60d807801000, 0x6032869a2501945c00c, 0x7803c802000070c0000000000002000, 0x6c00ffc3c40d2e1, 0xc30700000000000000000c060000000, 0x18c0001800600b7e14301800182]
theorem clip55_0 : secondTest 128 (rows55.getD 0 0) 654424623727865011635520056918024 649037107467969181035732874559496 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip55_1 : secondTest 128 (rows55.getD 1 0) 973565670881066603836534773776386 649047039851387421435567875817474 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip55_2 : secondTest 128 (rows55.getD 2 0) 2748779069440 549755813888 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip55_3 : secondTest 128 (rows55.getD 3 0) 129876179854176487291237854871552 48745281738865767151848805892096 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip55_4 : secondTest 128 (rows55.getD 4 0) 649037107316853467930555293141040 649037107316853467930538104850464 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip55_5 : secondTest 128 (rows55.getD 5 0) 9195052046562181288099840064 9175709196554859073885438016 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip55_6 : secondTest 128 (rows55.getD 6 0) 265887138172824281661318742550027186224 265845599163511732906533107692518518816 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip55_7 : secondTest 128 (rows55.getD 7 0) 681895015025093093133143729812537428 681570414767392073553248031671844948 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip55_8 : secondTest 128 (rows55.getD 8 0) 96342374223527519494016925171712 96341445617345434518697245933568 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip55_9 : secondTest 128 (rows55.getD 9 0) 8142895668073429581260322380677021696 2825943119108581388657422857079521280 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip55_10 : secondTest 128 (rows55.getD 10 0) 29453222874710774900133440572432076800 7976584968837283891183322281002668032 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip55_11 : secondTest 128 (rows55.getD 11 0) 28392451254499018129420 28392451166537976758284 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip55_12 : secondTest 128 (rows55.getD 12 0) 20605559109517165598125726499579371520 9970437064071443565048552932029505536 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip55_13 : secondTest 128 (rows55.getD 13 0) 486423927959638753 486406335773070049 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip55_14 : secondTest 128 (rows55.getD 14 0) 16576123767142821783976133612460310528 16202237828504271188102631465555066880 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip55_15 : secondTest 128 (rows55.getD 15 0) 71939173376451480183492413751682 31374354169148139331028065976706 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim55 : trimmed high55 kept55 active55 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip55_0
  · exact clip55_1
  · exact clip55_2
  · exact clip55_3
  · exact clip55_4
  · exact clip55_5
  · exact clip55_6
  · exact clip55_7
  · exact clip55_8
  · exact clip55_9
  · exact clip55_10
  · exact clip55_11
  · exact clip55_12
  · exact clip55_13
  · exact clip55_14
  · exact clip55_15

end T17.Maps.Walk
