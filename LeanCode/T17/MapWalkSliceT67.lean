import T17.MapWalkDash
import T17.MapWalkSlice67

/-! Original block 67, with 176 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active67 : List ℕ := [0x400000002020000008000000000000, 0x1088018080000042000001000, 0x5e7d8830221000000a40064000009, 0x100000101000000019101, 0x20202e01800000000000001000000, 0x8000000000000800000, 0x2004800000000, 0xc6000200001300a1c240, 0x5f800000000004020000400000000, 0x17e00000002000080ef7d0000300, 0x78800008000000000800000000000002, 0x1c0002000001000040304800000001, 0x8100003140000004880, 0x1600000000100000000000000000000, 0x282080000000000000000000408000, 0x84800400000300f4004001c7870bc400]
theorem clip67_0 : secondTest 128 (rows67.getD 0 0) 498622757735311639114876119936925696 332306998985065710183323527121207296 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip67_1 : secondTest 128 (rows67.getD 1 0) 399081033651590337302431272960 81858898582115316674351599616 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip67_2 : secondTest 128 (rows67.getD 2 0) 41048468533771639149450045480247305 30663874739330731437052783358902281 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip67_3 : secondTest 128 (rows67.getD 3 0) 1965094852044797893513477 1208925891953698189447425 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip67_4 : secondTest 128 (rows67.getD 4 0) 10425787438831136682991516884402176 10425386346258406778630568809594880 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip67_5 : secondTest 128 (rows67.getD 5 0) 10384593717107581762876539504951296 37778931862957170098176 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip67_6 : secondTest 128 (rows67.getD 6 0) 563259191066624 563259191066624 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip67_7 : secondTest 128 (rows67.getD 7 0) 27274339593293525931952030274 935028707723459443147328 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip67_8 : secondTest 128 (rows67.getD 8 0) 1360219517659295630040466047094489088 30991521874379757028484634827030528 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip67_9 : secondTest 128 (rows67.getD 9 0) 484242536541626300887419779548936 484242529287773929450356653163264 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip67_10 : secondTest 128 (rows67.getD 10 0) 160172304982714322367473702903973150722 160171974125907662799599912264436547586 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip67_11 : secondTest 128 (rows67.getD 11 0) 1474642892370581911356017679632695297 145384470495304924512079438256537601 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip67_12 : secondTest 128 (rows67.getD 12 0) 2475921104130446895007942784 38074080634551677241472 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip67_13 : secondTest 128 (rows67.getD 13 0) 1827810188667925865516273041873567744 1827688494205468251062349337060179968 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip67_14 : secondTest 128 (rows67.getD 14 0) 208351052658347487708456655538651136 208351052653511784429998138839826432 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip67_15 : secondTest 128 (rows67.getD 15 0) 176122952830420228435975999199271177768 176122790571143399044918545503790810112 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim67 : trimmed high67 kept67 active67 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip67_0
  · exact clip67_1
  · exact clip67_2
  · exact clip67_3
  · exact clip67_4
  · exact clip67_5
  · exact clip67_6
  · exact clip67_7
  · exact clip67_8
  · exact clip67_9
  · exact clip67_10
  · exact clip67_11
  · exact clip67_12
  · exact clip67_13
  · exact clip67_14
  · exact clip67_15

end T17.Maps.Walk
