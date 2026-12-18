import T17.MapWalkDash
import T17.MapWalkSlice29

/-! Original block 29, with 420 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active29 : List ℕ := [0x7c01407f603800000000000006a0f400, 0x8178bc3e000000e8001600000007c015, 0xf70e70f000000000000000002e3efe1f, 0x1ffbfffc7be80c000000000000000400, 0x614fe1307b36c0133d00000300000000, 0x2000ef78efae000786c0180032701000, 0x1400236f963f1e059600000000c00e04, 0x7f2f1582000672f1f3e0683c000140, 0x1de00009fe5500007d5e02000000000, 0x1a7bbd8800003d3ec12e000, 0x0, 0x0, 0x10006400000000, 0x1b8000000000000c03e0060000000, 0x1be9be8640037e02680, 0x30f00001800001000000000000000000]
theorem clip29_0 : secondTest 128 (rows29.getD 0 0) 334972279959413578310115106811895936000 164830771940157636874926158806729683968 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip29_1 : secondTest 128 (rows29.getD 1 0) 217301441651210138142143849127104463895 172097305084429893598094220768741670933 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip29_2 : secondTest 128 (rows29.getD 2 0) 328399652315663684645560197455678471711 328394297759528320604568275381322186271 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip29_3 : secondTest 128 (rows29.getD 3 0) 42514526676436067339863692779391550976 42514526399117702231924185426900812800 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip29_4 : secondTest 128 (rows29.getD 4 0) 132174483917259176843307214347165499392 129349874426206558616389781728994000896 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip29_5 : secondTest 128 (rows29.getD 5 0) 42540153180255049441313135854208684448 42540152942569352972625073150626893824 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip29_6 : secondTest 128 (rows29.getD 6 0) 26585278660976217010624623185483546116 26585278640859539923756779753109982724 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip29_7 : secondTest 128 (rows29.getD 7 0) 660376678309789490161153018102284656 660376678309789268221493894795231552 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip29_8 : secondTest 128 (rows29.getD 8 0) 2481918027105242465435651733400322048 2481917947864985970606426581580644352 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip29_9 : secondTest 128 (rows29.getD 9 0) 3987683987867312585873885045437491712 512262697949380931407241216 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip29_10 : secondTest 128 (rows29.getD 10 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip29_11 : secondTest 128 (rows29.getD 11 0) 20769187434139310514121985316880384 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip29_12 : secondTest 128 (rows29.getD 12 0) 13511263812321280 4504029124100096 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip29_13 : secondTest 128 (rows29.getD 13 0) 8924260225606735040648228427005952 8924260225606735040648157425827840 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip29_14 : secondTest 128 (rows29.getD 14 0) 8238486699696797542272 8238482196097035937408 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip29_15 : secondTest 128 (rows29.getD 15 0) 65049582258238161750604607586811510784 65049095162566569023993047272430501888 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim29 : trimmed high29 kept29 active29 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip29_0
  · exact clip29_1
  · exact clip29_2
  · exact clip29_3
  · exact clip29_4
  · exact clip29_5
  · exact clip29_6
  · exact clip29_7
  · exact clip29_8
  · exact clip29_9
  · exact clip29_10
  · exact clip29_11
  · exact clip29_12
  · exact clip29_13
  · exact clip29_14
  · exact clip29_15

end T17.Maps.Walk
