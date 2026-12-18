import T17.MapWalkDash
import T17.MapWalkSlice54

/-! Original block 54, with 521 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active54 : List ℕ := [0xddbfb893cc980, 0x100000010000000030186200801100, 0x14028df877eb141880281a, 0x2a00000000000208d5ba3dd2c4e08000, 0x3c0ce2004000000006, 0x86a921ff0baa01c16f237806f007818, 0x1004403b2800d004047ffab021e58, 0xf0280a07a00504009000200000000000, 0xc001a00000000000000009c438a3081, 0xc006849809ca0000781c729000c06000, 0xf0e060a7e054073a7efddc6c0c0e5c01, 0x1e7e0b680620103fb47e342bc001ff, 0xf6000f60c006004000000000000, 0x850000009106ed0770400000000b0000, 0x87f4020c1c1f002800443a47e3e30cbc, 0x3b8a000000b7ffa58201e05c00c]
theorem clip54_0 : secondTest 128 (rows54.getD 0 0) 4463999110203776 3901048082975104 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip54_1 : secondTest 128 (rows54.getD 1 0) 42826064489504743289955544499138605440 83076750046042251891370618068668672 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip54_2 : secondTest 128 (rows54.getD 2 0) 166153499508336512525399781518878747 24190580020210031008950298 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip54_3 : secondTest 128 (rows54.getD 3 0) 226633373281328165937807837995716476928 55827575822966476269667504711943618560 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip54_4 : secondTest 128 (rows54.getD 4 0) 5070602402031098923885142245383 1107732949170642747398 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip54_5 : secondTest 128 (rows54.getD 5 0) 19832345465122095498656235244540164120 11187171195661208454301726557190780952 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip54_6 : secondTest 128 (rows54.getD 6 0) 5197685517834916030842647747895006 5197685517834325694499891322166872 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip54_7 : secondTest 128 (rows54.getD 7 0) 321882695439668957078071830648224481280 319222614290938041818965061294025080832 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip54_8 : secondTest 128 (rows54.getD 8 0) 20582812847660330400182361634365911171 15951263292068685418276708023045599361 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip54_9 : secondTest 128 (rows54.getD 9 0) 255245623688099819991703646670976739352 255245618295633008864586593066178076672 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip54_10 : secondTest 128 (rows54.getD 10 0) 338789026972121964631116433615588678657 320179753896542927432665775685191490561 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip54_11 : secondTest 128 (rows54.getD 11 0) 158325393070040819495454780732735999 158325393069738588040410385682006527 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip54_12 : secondTest 128 (rows54.getD 12 0) 311842345108571374417153890451456 311842345108571374416329256730624 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip54_13 : secondTest 128 (rows54.getD 13 0) 177451937492345496982662784640564789248 176787323484277510413291175310067957760 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip54_14 : secondTest 128 (rows54.getD 14 0) 265793717713315734917085911193468792060 180712741388706355971182976015154744508 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip54_15 : secondTest 128 (rows54.getD 15 0) 5267771586850190829130726351683629 75474728315363200564942571159564 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim54 : trimmed high54 kept54 active54 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip54_0
  · exact clip54_1
  · exact clip54_2
  · exact clip54_3
  · exact clip54_4
  · exact clip54_5
  · exact clip54_6
  · exact clip54_7
  · exact clip54_8
  · exact clip54_9
  · exact clip54_10
  · exact clip54_11
  · exact clip54_12
  · exact clip54_13
  · exact clip54_14
  · exact clip54_15

end T17.Maps.Walk
