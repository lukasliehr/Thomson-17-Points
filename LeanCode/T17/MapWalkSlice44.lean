import T17.MapWalkBlocks
/-! Original block 44, with 367 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept44 : List ℕ := [0x60fd9220371207ee5665cf200080b11, 0x2601f952f4100d2, 0x80ec2305b201fd22940b7e292003ca0, 0x10002000000e0423ef2fde8, 0x10000000000000000028802848, 0x4008210000000158400a400000000000, 0x2200001ac20200011, 0x820060400000000000000000000, 0x958e040000f6140a0200348400000002, 0x28055020000a0000100060010098, 0x11402800208000080040000000000000, 0x81980362fe99200403701b0108069c51, 0x2902009032521dbe6000000000000000, 0xa002200000000001001002f65423a0c, 0x12008018180000001000000001c0000, 0x2307f83530000000000004801d074350]
theorem veto44_0 : veto 128 (rows44.getD 0 0) 8057656405294252652947969636372581137 = true := by decide +kernel
theorem veto44_1 : veto 128 (rows44.getD 1 0) 171171511443456210 = true := by decide +kernel
theorem veto44_2 : veto 128 (rows44.getD 2 0) 10710454740915695468900205451068587168 = true := by decide +kernel
theorem veto44_3 : veto 128 (rows44.getD 3 0) 309494454554557383143783912 = true := by decide +kernel
theorem veto44_4 : veto 128 (rows44.getD 4 0) 1267650600228229401497382692936 = true := by decide +kernel
theorem veto44_5 : veto 128 (rows44.getD 5 0) 85112799424619821342290418580892680192 = true := by decide +kernel
theorem veto44_6 : veto 128 (rows44.getD 6 0) 39199332995417767953 = true := by decide +kernel
theorem veto44_7 : veto 128 (rows44.getD 7 0) 164796439775432028723500464209920 = true := by decide +kernel
theorem veto44_8 : veto 128 (rows44.getD 8 0) 198792358655800315576166748086119432194 = true := by decide +kernel
theorem veto44_9 : veto 128 (rows44.getD 9 0) 811717322445234541377820236513432 = true := by decide +kernel
theorem veto44_10 : veto 128 (rows44.getD 10 0) 22929994233732207841193311401628663808 = true := by decide +kernel
theorem veto44_11 : veto 128 (rows44.getD 11 0) 172259709269134488091828943741325319249 = true := by decide +kernel
theorem veto44_12 : veto 128 (rows44.getD 12 0) 54508743845327545367080323215213461504 = true := by decide +kernel
theorem veto44_13 : veto 128 (rows44.getD 13 0) 13292969559775682886985687992493029900 = true := by decide +kernel
theorem veto44_14 : veto 128 (rows44.getD 14 0) 1495543873841330856580756108268535808 = true := by decide +kernel
theorem veto44_15 : veto 128 (rows44.getD 15 0) 46564360182011398686732560207343731536 = true := by decide +kernel

theorem served44 : Served high44 kept44 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto44_0
  · exact veto44_1
  · exact veto44_2
  · exact veto44_3
  · exact veto44_4
  · exact veto44_5
  · exact veto44_6
  · exact veto44_7
  · exact veto44_8
  · exact veto44_9
  · exact veto44_10
  · exact veto44_11
  · exact veto44_12
  · exact veto44_13
  · exact veto44_14
  · exact veto44_15

end T17.Maps.Walk
