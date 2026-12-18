import T17.MapWalkDash
import T17.MapWalkSlice20

/-! Original block 20, with 528 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active20 : List ℕ := [0xa20080262010000000000000, 0x205a07880000004a4020000002a1, 0x1c00400080000000000000000, 0x4200407210c300042004024208400000, 0x40783b4064c0fe1a403df015dc7fe384, 0x3c1cc2c2cfb07c1e9857032fb0fa01, 0x8001084004001082000000004000028, 0x8e6007dc01a1107fa044b703ff8e0042, 0xe07ed954c032f30f101e9bfc1ff01898, 0x800000000000f8820a7abe4050247b81, 0x18c03fc001000cf9b8129c0bfc3, 0x3e261000022b200b000100000001000, 0x388900000fd06c240b00e7b00f8, 0xb00d61573fe7000000130788663e3800, 0x2020183140040000000000000720, 0x78ff390846002718c2118a30000a31c6]
theorem clip20_0 : secondTest 128 (rows20.getD 0 0) 208603173192339922078291460096 50137176757254329857805910016 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip20_1 : secondTest 128 (rows20.getD 1 0) 5848466831286945110384930619130529 656169972752117481854434289910433 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip20_2 : secondTest 128 (rows20.getD 2 0) 20431008810197753701378864185344 138654120250815001895077150720 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip20_3 : secondTest 128 (rows20.getD 3 0) 87730354836002474981736936480939442176 87730354833217108712753205741847838720 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip20_4 : secondTest 128 (rows20.getD 4 0) 86359483117577964281113026806646040452 85694869117209626247571560741132559236 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip20_5 : secondTest 128 (rows20.getD 5 0) 86723623543486927748797925094987987585 312121149535692647868222908423797249 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip20_6 : secondTest 128 (rows20.getD 6 0) 31901989422224669850920632881558585388 10634158943027813417551416721848401960 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip20_7 : secondTest 128 (rows20.getD 7 0) 274999780461477497380190340712275771587 189248995307444576083454848631416160322 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip20_8 : secondTest 128 (rows20.getD 8 0) 309039624408170383687385363592615827612 298405708457528903411930998795901343896 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip20_9 : secondTest 128 (rows20.getD 9 0) 170141183460470438629121321207964957569 170141183460470405277406910041108544385 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip20_10 : secondTest 128 (rows20.getD 10 0) 842671969606512728604871544061923 31375585460279890950280190148547 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip20_11 : secondTest 128 (rows20.getD 11 0) 90280799461845842598484793167982893056 5163110471157116946573438566268932096 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip20_12 : secondTest 128 (rows20.getD 12 0) 74281373483692713653349929124091 71666824758976748147943226933496 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip20_13 : secondTest 128 (rows20.getD 13 0) 234013611564879130058742662971927771136 234013601423664656826350507559307065344 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip20_14 : secondTest 128 (rows20.getD 14 0) 900356483192374561081405768484704 651579895697216027647736534796064 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip20_15 : secondTest 128 (rows20.getD 15 0) 160832553253217811463732448780406632902 160832551945953129369553944291920458182 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim20 : trimmed high20 kept20 active20 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip20_0
  · exact clip20_1
  · exact clip20_2
  · exact clip20_3
  · exact clip20_4
  · exact clip20_5
  · exact clip20_6
  · exact clip20_7
  · exact clip20_8
  · exact clip20_9
  · exact clip20_10
  · exact clip20_11
  · exact clip20_12
  · exact clip20_13
  · exact clip20_14
  · exact clip20_15

end T17.Maps.Walk
