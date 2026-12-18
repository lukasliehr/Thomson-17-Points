import T17.MapWalkDash
import T17.MapWalkSlice34

/-! Original block 34, with 253 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active34 : List ℕ := [0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1000008120b0100000000000000000, 0x0, 0x280000000000000000, 0x200000000000000002032000000000, 0x8000400000000000000000000000000, 0xb0006004808640105842024000000010, 0x800000005c28482bcfcea7cfba80dc3, 0x77007f62fdc01831003a332e7379fe4, 0xb000000001c771c4239fe95fcf3ffa3f, 0x20867d040c487c5e7b001f0e6001e043]
theorem clip34_0 : secondTest 128 (rows34.getD 0 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip34_1 : secondTest 128 (rows34.getD 1 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip34_2 : secondTest 128 (rows34.getD 2 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip34_3 : secondTest 128 (rows34.getD 3 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip34_4 : secondTest 128 (rows34.getD 4 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip34_5 : secondTest 128 (rows34.getD 5 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip34_6 : secondTest 128 (rows34.getD 6 0) 124625306391691660582004765099032576 83076789699640566886560177265311744 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip34_7 : secondTest 128 (rows34.getD 7 0) 16640 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip34_8 : secondTest 128 (rows34.getD 8 0) 814394927816661532672 737869762948382064640 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip34_9 : secondTest 128 (rows34.getD 9 0) 176538093190184139373136535911137280 166153499473114484113542268462301184 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip34_10 : secondTest 128 (rows34.getD 10 0) 265845842545898419143323977186912763968 10633905095917741589912152271247900672 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip34_11 : secondTest 128 (rows34.getD 11 0) 319032253567399377750817112725089419280 233946074726156174098411077960170733584 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip34_12 : secondTest 128 (rows34.getD 12 0) 186099707856968278350502126486685487043 10633823968061909405412905456950054339 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip34_13 : secondTest 128 (rows34.getD 13 0) 10551233296132184387259220141220012004 9886294700457282157404419196062244836 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip34_14 : secondTest 128 (rows34.getD 14 0) 233944127268599350809199767729844780863 233944127258695792124536128511145933375 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip34_15 : secondTest 128 (rows34.getD 15 0) 43233599384975803654912595911621337155 43233599266075531444174587320919515203 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim34 : trimmed high34 kept34 active34 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip34_0
  · exact clip34_1
  · exact clip34_2
  · exact clip34_3
  · exact clip34_4
  · exact clip34_5
  · exact clip34_6
  · exact clip34_7
  · exact clip34_8
  · exact clip34_9
  · exact clip34_10
  · exact clip34_11
  · exact clip34_12
  · exact clip34_13
  · exact clip34_14
  · exact clip34_15

end T17.Maps.Walk
