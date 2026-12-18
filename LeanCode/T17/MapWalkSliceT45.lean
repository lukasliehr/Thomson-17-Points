import T17.MapWalkDash
import T17.MapWalkSlice45

/-! Original block 45, with 387 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active45 : List ℕ := [0xb300001703080402cc2118000004, 0x5fa010000000d000000000000000000, 0x80b7802088801c053010058e39e60286, 0x94d7347f1f900203b403a70000d00a0b, 0x301ed6407ba001800000020d00fc38be, 0x442020000008fc1f890250307ae05800, 0x40861010000000015d814660000003b2, 0xf0a43303f3a0010021800000000a0500, 0x39d00c400100e28b000001bb80c0010, 0x800000000307bf11063ee1cd187e6467, 0xf02002000008000004600200800000c8, 0x21b243b4a34634573b40, 0xb10800088000000000, 0x0, 0x0, 0x110000000000000000000]
theorem clip45_0 : secondTest 128 (rows45.getD 0 0) 3630551386031157589184369115267077 3630551346873257819441996224266244 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip45_1 : secondTest 128 (rows45.getD 1 0) 7965008734004491537518088608475512832 7944234475967951314086360636345810944 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip45_2 : secondTest 128 (rows45.getD 2 0) 171135754275340537305705918107165852615 171093972511556409220553569607111541382 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip45_3 : secondTest 128 (rows45.getD 3 0) 197843151957796849945960145927179078159 197843151957796696463861217931679500811 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip45_4 : secondTest 128 (rows45.getD 4 0) 63963708235794947548271955606415112894 63963058247949680521340495162364410046 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip45_5 : secondTest 128 (rows45.getD 5 0) 90554306249965572725566388194837026816 90554306249965572719657630264926951424 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip45_6 : secondTest 128 (rows45.getD 6 0) 85766725862777628839342409061503075250 85766685295482541448207410988144657330 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip45_7 : secondTest 128 (rows45.getD 7 0) 322865841824955948208570982242265466112 319867290389152085248482934593713472768 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip45_8 : secondTest 128 (rows45.getD 8 0) 37036669179134190321924075896879972400 4802890122883978028997371299080437776 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip45_9 : secondTest 128 (rows45.getD 9 0) 255211775191815752799493840756895809143 170141183461407051527931563965358695527 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip45_10 : secondTest 128 (rows45.getD 10 0) 319222452061394724239496477056153223896 319180913052681802691239689452804636872 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip45_11 : secondTest 128 (rows45.getD 11 0) 160307085355265344092992 159126493083636862499648 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip45_12 : secondTest 128 (rows45.getD 12 0) 3274873543198777540608 3265650171144742895616 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip45_13 : secondTest 128 (rows45.getD 13 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip45_14 : secondTest 128 (rows45.getD 14 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip45_15 : secondTest 128 (rows45.getD 15 0) 119759214005574202619330560 1284483683340543498125312 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim45 : trimmed high45 kept45 active45 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip45_0
  · exact clip45_1
  · exact clip45_2
  · exact clip45_3
  · exact clip45_4
  · exact clip45_5
  · exact clip45_6
  · exact clip45_7
  · exact clip45_8
  · exact clip45_9
  · exact clip45_10
  · exact clip45_11
  · exact clip45_12
  · exact clip45_13
  · exact clip45_14
  · exact clip45_15

end T17.Maps.Walk
