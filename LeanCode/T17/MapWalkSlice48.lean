import T17.MapWalkBlocks
/-! Original block 48, with 375 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept48 : List ℕ := [0xdc0b416f54b4b8af81a02be21000000f, 0x8742181f3f637e60ef30ac1800004003, 0xa1180e3f04fc00af800313bc2da3906a, 0x7751d40c006800b403c039bbc2ba7397, 0x6660cc20c40060800000402095bffa, 0x1091910c08412803e00007600000000, 0xef222f017d07bd8840442a7e24f8e028, 0x40d71ac4040b303e, 0x2000000000000000, 0x0, 0x0, 0x0, 0xd0320000000000000010000000000, 0x828021c00001000000000000000, 0x62c20013b108, 0x0]
theorem veto48_0 : veto 128 (rows48.getD 0 0) 292488601515290871210147611991326326799 = true := by decide +kernel
theorem veto48_1 : veto 128 (rows48.getD 1 0) 179788960277148303128967931291865464835 = true := by decide +kernel
theorem veto48_2 : veto 128 (rows48.getD 2 0) 214130611392627573505869590158645629034 = true := by decide +kernel
theorem veto48_3 : veto 128 (rows48.getD 3 0) 158603008365645965844690072473947501463 = true := by decide +kernel
theorem veto48_4 : veto 128 (rows48.getD 4 0) 531577563578127443433991550501502970 = true := by decide +kernel
theorem veto48_5 : veto 128 (rows48.getD 5 0) 1376467054983208303685470377041985536 = true := by decide +kernel
theorem veto48_6 : veto 128 (rows48.getD 6 0) 317862982476959595655212952816933462056 = true := by decide +kernel
theorem veto48_7 : veto 128 (rows48.getD 7 0) 4672232567603933246 = true := by decide +kernel
theorem veto48_8 : veto 128 (rows48.getD 8 0) 2305843009213693952 = true := by decide +kernel
theorem veto48_9 : veto 128 (rows48.getD 9 0) 0 = true := by decide +kernel
theorem veto48_10 : veto 128 (rows48.getD 10 0) 0 = true := by decide +kernel
theorem veto48_11 : veto 128 (rows48.getD 11 0) 0 = true := by decide +kernel
theorem veto48_12 : veto 128 (rows48.getD 12 0) 67563241690964170640972386951757824 = true := by decide +kernel
theorem veto48_13 : veto 128 (rows48.getD 13 0) 165429056149727681716578716483584 = true := by decide +kernel
theorem veto48_14 : veto 128 (rows48.getD 14 0) 108585364467976 = true := by decide +kernel
theorem veto48_15 : veto 128 (rows48.getD 15 0) 0 = true := by decide +kernel

theorem served48 : Served high48 kept48 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto48_0
  · exact veto48_1
  · exact veto48_2
  · exact veto48_3
  · exact veto48_4
  · exact veto48_5
  · exact veto48_6
  · exact veto48_7
  · exact veto48_8
  · exact veto48_9
  · exact veto48_10
  · exact veto48_11
  · exact veto48_12
  · exact veto48_13
  · exact veto48_14
  · exact veto48_15

end T17.Maps.Walk
