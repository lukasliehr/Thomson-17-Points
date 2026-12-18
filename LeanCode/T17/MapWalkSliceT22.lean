import T17.MapWalkDash
import T17.MapWalkSlice22

/-! Original block 22, with 325 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active22 : List ℕ := [0x240050100f39500243c05000900028eb, 0xc058046800003d48040082800ceebe60, 0xb9400, 0x0, 0x0, 0x0, 0x40020000000, 0x800600000000000000000000000000, 0x28818000000103908008002c800f0000, 0x800a00040200080008000000000000, 0x80dc120068280c0012, 0xa003be2edc07f6380110808840000221, 0x3e83e43f5915df60f806060ff0224bf0, 0xd000000000000000001c209eaf303c0b, 0x181be002480006c000000001200006, 0x102785f201602cfa07c43fac0417b0f0]
theorem clip22_0 : secondTest 128 (rows22.getD 0 0) 303083792619684369646467355532341820143 47853831713387425536532689019180427499 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip22_1 : secondTest 128 (rows22.getD 1 0) 255668949259812006922125530226029936241 255668786683622517911823846986455367264 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip22_2 : secondTest 128 (rows22.getD 2 0) 1029120 758784 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip22_3 : secondTest 128 (rows22.getD 3 0) 154742578841764017276452864 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip22_4 : secondTest 128 (rows22.getD 4 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip22_5 : secondTest 128 (rows22.getD 5 0) 2596782254567527928965996516212736 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip22_6 : secondTest 128 (rows22.getD 6 0) 72061992621309952 4398583382016 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip22_7 : secondTest 128 (rows22.getD 7 0) 664745833554881672309660424224112640 664735692350079846474447213647888384 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip22_8 : secondTest 128 (rows22.getD 8 0) 53841522274578120853675737071610724352 53841522274578120852522815565929054208 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip22_9 : secondTest 128 (rows22.getD 9 0) 664816981685178414852719687392821248 664816823228852491656956925391667200 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip22_10 : secondTest 128 (rows22.getD 10 0) 4951762684062309081441700883 2377040979120096018450 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip22_11 : secondTest 128 (rows22.getD 11 0) 215355699422856313645528508932586209825 212695913586578640997717174515084034593 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip22_12 : secondTest 128 (rows22.getD 12 0) 83096956045602959783836297467316816880 83096956035467325711680169296034679792 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip22_13 : secondTest 128 (rows22.getD 13 0) 277144037121154959500452111725353778187 276479423123262501563999785703575665675 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip22_14 : secondTest 128 (rows22.getD 14 0) 125180507401413583965141784839847942 125180497478550456568265377117634566 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip22_15 : secondTest 128 (rows22.getD 15 0) 21474486836928172786630116145586745596 21472864244159880652984941366392369392 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim22 : trimmed high22 kept22 active22 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip22_0
  · exact clip22_1
  · exact clip22_2
  · exact clip22_3
  · exact clip22_4
  · exact clip22_5
  · exact clip22_6
  · exact clip22_7
  · exact clip22_8
  · exact clip22_9
  · exact clip22_10
  · exact clip22_11
  · exact clip22_12
  · exact clip22_13
  · exact clip22_14
  · exact clip22_15

end T17.Maps.Walk
