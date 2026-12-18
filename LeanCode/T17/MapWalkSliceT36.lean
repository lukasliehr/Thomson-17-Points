import T17.MapWalkDash
import T17.MapWalkSlice36

/-! Original block 36, with 521 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active36 : List ℕ := [0x5f20280001e293f90022143213024360, 0x63000001000f7e6fb01a04027093698f, 0xfc7105feffdcc03e46b80340005fdf00, 0x1eedeadfb7fdf3fe01a0250f3eb0042f, 0xe7cf943405f01e7e30807e002899eeeb, 0x7f77c6c18c070f60008334006009ffd5, 0x302381749f, 0x1880000000000519120000000000000, 0x801b390c2c3c0000000142001c000000, 0x178084f93f206b21e46486, 0x1800000000000000000000000000000, 0x600001060000001018000000000c020, 0x8020, 0x4060002121d024b27c2000000, 0xc0a80620204008000000000000000006, 0x1e8000600091d3803087cfab6b3783c]
theorem clip36_0 : secondTest 128 (rows36.getD 0 0) 126776345916700210883738385711510995940 126443624396007669502967704307460359008 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip36_1 : secondTest 128 (rows36.getD 1 0) 131676648887678072262291075449554172303 131593571661953564897490349064570759567 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip36_2 : secondTest 128 (rows36.getD 2 0) 335554902246429348817008340063794233088 335552306098000081403194074809185066752 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip36_3 : secondTest 128 (rows36.getD 3 0) 42524482805494886579331698146533311599 41112178037690492757216541597104079919 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip36_4 : secondTest 128 (rows36.getD 4 0) 318846419677666750000717561860372295423 308129478394355778393446950294682988267 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip36_5 : secondTest 128 (rows36.getD 5 0) 170098504332528866994892451986266521557 169433870042323285092486939373170458581 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip36_6 : secondTest 128 (rows36.getD 6 0) 245414065311 206754116767 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip36_7 : secondTest 128 (rows36.getD 7 0) 2368011886045541330142447373958250496 2035380368545653935027582866282250240 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip36_8 : secondTest 128 (rows36.getD 8 0) 171611760577776497160582427799640342528 170282532537424906375360258050210398208 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip36_9 : secondTest 128 (rows36.getD 9 0) 28449988623141669668420742 28412209691270998745441414 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip36_10 : secondTest 128 (rows36.getD 10 0) 172135025454146605541043014306304622592 1993841993677373809355710590420516864 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip36_11 : secondTest 128 (rows36.getD 11 0) 7975369272070656427056306473847013424 7975369272070656427056200920730746912 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip36_12 : secondTest 128 (rows36.getD 12 0) 1687648 32800 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip36_13 : secondTest 128 (rows36.getD 13 0) 477542633488298123601721163776 318769569894850095663770763264 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip36_14 : secondTest 128 (rows36.getD 14 0) 256167282052568750098242827533215072262 256084205302677450351275667057585160198 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip36_15 : secondTest 128 (rows36.getD 15 0) 2534981681026243708468507980804094270 2533841342344989282549672778117904444 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim36 : trimmed high36 kept36 active36 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip36_0
  · exact clip36_1
  · exact clip36_2
  · exact clip36_3
  · exact clip36_4
  · exact clip36_5
  · exact clip36_6
  · exact clip36_7
  · exact clip36_8
  · exact clip36_9
  · exact clip36_10
  · exact clip36_11
  · exact clip36_12
  · exact clip36_13
  · exact clip36_14
  · exact clip36_15

end T17.Maps.Walk
