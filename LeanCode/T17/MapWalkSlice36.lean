import T17.MapWalkBlocks
/-! Original block 36, with 648 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept36 : List ℕ := [0x5f603c7001e29bf924321472130243e4, 0x63100007020f7f7fb01e0c0270db798f, 0xfc7185feffdcc03e46b80341807fff00, 0x1ffdeadffffdf3fe01e0270fbfb2046f, 0xefdf96340df01e7e31807f012a9beeff, 0x7ff7c7c1ac070f600083b6006009ffd5, 0x3923d1749f, 0x1c81000000000519360000000000000, 0x811b390cbc3cb0800501d2003c000000, 0x178884f93f276f21e47c86, 0x81800000000000000000000000000000, 0x600001060000001018060000000c030, 0x19c060, 0x6070602121f82eb27ca000000, 0xc0b8062020c008000000000000000006, 0x1e8383f1909fdf9330e7efebeb3793e]
theorem veto36_0 : veto 128 (rows36.getD 0 0) 126776345916700210883738385711510995940 = true := by decide +kernel
theorem veto36_1 : veto 128 (rows36.getD 1 0) 131676648887678072262291075449554172303 = true := by decide +kernel
theorem veto36_2 : veto 128 (rows36.getD 2 0) 335554902246429348817008340063794233088 = true := by decide +kernel
theorem veto36_3 : veto 128 (rows36.getD 3 0) 42524482805494886579331698146533311599 = true := by decide +kernel
theorem veto36_4 : veto 128 (rows36.getD 4 0) 318846419677666750000717561860372295423 = true := by decide +kernel
theorem veto36_5 : veto 128 (rows36.getD 5 0) 170098504332528866994892451986266521557 = true := by decide +kernel
theorem veto36_6 : veto 128 (rows36.getD 6 0) 245414065311 = true := by decide +kernel
theorem veto36_7 : veto 128 (rows36.getD 7 0) 2368011886045541330142447373958250496 = true := by decide +kernel
theorem veto36_8 : veto 128 (rows36.getD 8 0) 171611760577776497160582427799640342528 = true := by decide +kernel
theorem veto36_9 : veto 128 (rows36.getD 9 0) 28449988623141669668420742 = true := by decide +kernel
theorem veto36_10 : veto 128 (rows36.getD 10 0) 172135025454146605541043014306304622592 = true := by decide +kernel
theorem veto36_11 : veto 128 (rows36.getD 11 0) 7975369272070656427056306473847013424 = true := by decide +kernel
theorem veto36_12 : veto 128 (rows36.getD 12 0) 1687648 = true := by decide +kernel
theorem veto36_13 : veto 128 (rows36.getD 13 0) 477542633488298123601721163776 = true := by decide +kernel
theorem veto36_14 : veto 128 (rows36.getD 14 0) 256167282052568750098242827533215072262 = true := by decide +kernel
theorem veto36_15 : veto 128 (rows36.getD 15 0) 2534981681026243708468507980804094270 = true := by decide +kernel

theorem served36 : Served high36 kept36 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto36_0
  · exact veto36_1
  · exact veto36_2
  · exact veto36_3
  · exact veto36_4
  · exact veto36_5
  · exact veto36_6
  · exact veto36_7
  · exact veto36_8
  · exact veto36_9
  · exact veto36_10
  · exact veto36_11
  · exact veto36_12
  · exact veto36_13
  · exact veto36_14
  · exact veto36_15

end T17.Maps.Walk
