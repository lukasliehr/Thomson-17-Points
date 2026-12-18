import T17.MapWalkDash
import T17.MapWalkSlice7

/-! Original block 7, with 197 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active7 : List ℕ := [0x10004000200000000000c000404000, 0x44000000000000000000000000000000, 0x6800c0000009200000000000000, 0x1, 0x10002000000000000000000000, 0x30002600000000000000, 0x300006000000000, 0x1f8000000003000c80000000140, 0x0, 0x0, 0x0, 0x40002000204000000000000000000000, 0xe1bccd006c87f7300200000000030200, 0x307c780002bf2c010b1a2eecd8089ff2, 0x4884210000000000000000000000d98, 0x1fc027619f0b22d8340042c08ff98024]
theorem clip7_0 : secondTest 128 (rows7.getD 0 0) 8105193143406997409164126327064772640 83081820377643781201762886308872192 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip7_1 : secondTest 128 (rows7.getD 1 0) 90387504188772269548195401095597523136 90387503713374279357458880099063431168 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip7_2 : secondTest 128 (rows7.getD 2 0) 170141341286682780274624339609668026368 131839376243864234305211368210432 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip7_3 : secondTest 128 (rows7.getD 3 0) 5 1 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip7_4 : secondTest 128 (rows7.getD 4 0) 1267698957261013986663691452416 1267689285854457069630293803008 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip7_5 : secondTest 128 (rows7.getD 5 0) 845329397122700815630336 226676329366316411518976 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip7_6 : secondTest 128 (rows7.getD 6 0) 801665335244619776 216173194430644224 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip7_7 : secondTest 128 (rows7.getD 7 0) 2658496160867196575293293022964351296 39930993907192685131562297065792 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip7_8 : secondTest 128 (rows7.getD 8 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip7_9 : secondTest 128 (rows7.getD 9 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip7_10 : secondTest 128 (rows7.getD 10 0) 1313295932156967751578935510433792 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip7_11 : secondTest 128 (rows7.getD 11 0) 86400794242399348756838237975185719296 85071240777322824286035596636357394432 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip7_12 : secondTest 128 (rows7.getD 12 0) 300056608912362124985710122475056210712 300056608788568120946419572948848542208 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip7_13 : secondTest 128 (rows7.getD 13 0) 71759976529423201603134181905103757298 64449222498136801380332472234934837234 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip7_14 : secondTest 128 (rows7.getD 14 0) 6025073582101761792696748016476097944 6024404262584841287572757757183397272 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip7_15 : secondTest 128 (rows7.getD 15 0) 42212874143904920820434461504371786292 42203787614498964557796987302615547940 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim7 : trimmed high7 kept7 active7 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip7_0
  · exact clip7_1
  · exact clip7_2
  · exact clip7_3
  · exact clip7_4
  · exact clip7_5
  · exact clip7_6
  · exact clip7_7
  · exact clip7_8
  · exact clip7_9
  · exact clip7_10
  · exact clip7_11
  · exact clip7_12
  · exact clip7_13
  · exact clip7_14
  · exact clip7_15

end T17.Maps.Walk
