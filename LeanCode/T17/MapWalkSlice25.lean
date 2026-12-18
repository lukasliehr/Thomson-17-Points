import T17.MapWalkBlocks
/-! Original block 25, with 491 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept25 : List ℕ := [0x4d8c9c03f14a1067e0008000ec000000, 0xf88298b3e7c0ce5c761f008c1, 0xfa0e40582c0f180f803b4d4ab87c0000, 0x340001fc7c4037b07e2e8dcebe0, 0xa0000001d83100000000900004000000, 0x31800000000000102459c86001, 0x5d79a0290000406c61d805c1856e3b00, 0x580000000a4007d3890c19f41fcb836, 0x9171907e20800000013103f0004011b2, 0x800480000290007a78806063801f03e5, 0x2800000000000c, 0xc98c5cd120001980c01414000002c780, 0x100513e0442b2000000003088319a07, 0x1226b20c63d1f8fb17791f, 0x33210c878002000000000, 0x0]
theorem veto25_0 : veto 128 (rows25.getD 0 0) 103080641603891480636581613113461178368 = true := by decide +kernel
theorem veto25_1 : veto 128 (rows25.getD 1 0) 1230562622569850216501497301185 = true := by decide +kernel
theorem veto25_2 : veto 128 (rows25.getD 2 0) 332380996162176978717090249357083279360 = true := by decide +kernel
theorem veto25_3 : veto 128 (rows25.getD 3 0) 65917869631935079663714852203488 = true := by decide +kernel
theorem veto25_4 : veto 128 (rows25.getD 4 0) 212676479471722701665445277242253901824 = true := by decide +kernel
theorem veto25_5 : veto 128 (rows25.getD 5 0) 3921794044456084728628736712705 = true := by decide +kernel
theorem veto25_6 : veto 128 (rows25.getD 6 0) 124249719961771441905965574720714586880 = true := by decide +kernel
theorem veto25_7 : veto 128 (rows25.getD 7 0) 7310753977015303445306717782409001014 = true := by decide +kernel
theorem veto25_8 : veto 128 (rows25.getD 8 0) 193327719593616902550203123947358130610 = true := by decide +kernel
theorem veto25_9 : veto 128 (rows25.getD 9 0) 170164548797125696052868710742576006117 = true := by decide +kernel
theorem veto25_10 : veto 128 (rows25.getD 10 0) 11258999068426252 = true := by decide +kernel
theorem veto25_11 : veto 128 (rows25.getD 11 0) 267903631263236108505054113720439064448 = true := by decide +kernel
theorem veto25_12 : veto 128 (rows25.getD 12 0) 1330875784427457267210974393080584711 = true := by decide +kernel
theorem veto25_13 : veto 128 (rows25.getD 13 0) 21943399092645510407223583 = true := by decide +kernel
theorem veto25_14 : veto 128 (rows25.getD 14 0) 3863205376188491367448576 = true := by decide +kernel
theorem veto25_15 : veto 128 (rows25.getD 15 0) 0 = true := by decide +kernel

theorem served25 : Served high25 kept25 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto25_0
  · exact veto25_1
  · exact veto25_2
  · exact veto25_3
  · exact veto25_4
  · exact veto25_5
  · exact veto25_6
  · exact veto25_7
  · exact veto25_8
  · exact veto25_9
  · exact veto25_10
  · exact veto25_11
  · exact veto25_12
  · exact veto25_13
  · exact veto25_14
  · exact veto25_15

end T17.Maps.Walk
