import T17.MapWalkDash
import T17.MapWalkSlice25

/-! Original block 25, with 394 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active25 : List ℕ := [0x18c8801a1480007e0000000e4000000, 0xf88218b343c0ce5c760f000c1, 0x720e00402c0f180d80384008387c0000, 0x200001fc7c4035307e2e8dcebe0, 0xa0000001d83000000000900004000000, 0x10800000000000102459c86001, 0x5d79a0090000006461d80580054c3b00, 0x80000000a400783890c19f41f4b832, 0x9011906c00800000003003b0000001a2, 0x800480000080006078806063801e03e5, 0x0, 0xc18c5cd120001980c004140000004780, 0x100103e0002a2000000002088319a03, 0x1006b20c23d1f0fb11591f, 0x33200c878000000000000, 0x0]
theorem clip25_0 : secondTest 128 (rows25.getD 0 0) 103080641603891480636581613113461178368 2058908092828180267856989915646525440 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip25_1 : secondTest 128 (rows25.getD 1 0) 1230562622569850216501497301185 1230552950974214172712559968449 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip25_2 : secondTest 128 (rows25.getD 2 0) 332380996162176978717090249357083279360 151604688759737885916026907138203582464 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip25_3 : secondTest 128 (rows25.getD 3 0) 65917869631935079663714852203488 40564857627370480374781719669728 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip25_4 : secondTest 128 (rows25.getD 4 0) 212676479471722701665445277242253901824 212676479471721492739625662613079195648 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip25_5 : secondTest 128 (rows25.getD 5 0) 3921794044456084728628736712705 1307264681485361588041786351617 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip25_6 : secondTest 128 (rows25.getD 6 0) 124249719961771441905965574720714586880 124249717426469939070477915199015500544 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip25_7 : secondTest 128 (rows25.getD 7 0) 7310753977015303445306717782409001014 664613998090723988553962112458995762 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip25_8 : secondTest 128 (rows25.getD 8 0) 193327719593616902550203123947358130610 191500029663402197653846931012591813026 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip25_9 : secondTest 128 (rows25.getD 9 0) 170164548797125696052868710742576006117 170164548796487382740496840621882737637 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip25_10 : secondTest 128 (rows25.getD 10 0) 11258999068426252 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip25_11 : secondTest 128 (rows25.getD 11 0) 267903631263236108505054113720439064448 257269807296956781521819153638568773504 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip25_12 : secondTest 128 (rows25.getD 12 0) 1330875784427457267210974393080584711 1329557426487833059028975296623778307 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip25_13 : secondTest 128 (rows25.getD 13 0) 21943399092645510407223583 19374431707949990541351199 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip25_14 : secondTest 128 (rows25.getD 14 0) 3863205376188491367448576 3862910228283174575669248 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip25_15 : secondTest 128 (rows25.getD 15 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim25 : trimmed high25 kept25 active25 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip25_0
  · exact clip25_1
  · exact clip25_2
  · exact clip25_3
  · exact clip25_4
  · exact clip25_5
  · exact clip25_6
  · exact clip25_7
  · exact clip25_8
  · exact clip25_9
  · exact clip25_10
  · exact clip25_11
  · exact clip25_12
  · exact clip25_13
  · exact clip25_14
  · exact clip25_15

end T17.Maps.Walk
