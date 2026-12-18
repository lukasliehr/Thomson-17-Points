import T17.MapWalkDash
import T17.MapWalkSlice70

/-! Original block 70, with 65 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active70 : List ℕ := [0x20308000040010000000020000883, 0x0, 0x0, 0x0, 0x40000000080600000, 0x20002000000400000002000000000000, 0xc7408000000000000040080000000010, 0x100000000000000000000000000, 0x1000000000000200, 0x10e0000000540004004420002220, 0x400001600004000000000000000, 0x300000078000000000800000000, 0x2000001000000000000400000002000, 0x0, 0x8000000000000000000000000000000, 0x300000000000000000000]
theorem clip70_0 : secondTest 128 (rows70.getD 0 0) 10448610072836907654177571179862915 10446074771482974284681314304002179 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip70_1 : secondTest 128 (rows70.getD 1 0) 302231454903657293676544 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip70_2 : secondTest 128 (rows70.getD 2 0) 1329227995862287125359143327461539840 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip70_3 : secondTest 128 (rows70.getD 3 0) 151115727451828646838272 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip70_4 : secondTest 128 (rows70.getD 4 0) 633825309669528131069525622912 73786976296991981568 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip70_5 : secondTest 128 (rows70.getD 5 0) 63803603609818820858975046708714536960 42535944902229460489654413707664424960 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip70_6 : secondTest 128 (rows70.getD 6 0) 264853221419895705650276544140151882256 264851274308573755089915845203625771024 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip70_7 : secondTest 128 (rows70.getD 7 0) 20282421090217844194000527949824 20282409603651670423947251286016 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip70_8 : secondTest 128 (rows70.getD 8 0) 1152921504606847520 1152921504606847488 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip70_9 : secondTest 128 (rows70.getD 9 0) 342265971548218198884506669163168 342265662063171466032493969285664 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip70_10 : secondTest 128 (rows70.getD 10 0) 243391417720271259055777084604416 81129665010979324903649276067840 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip70_11 : secondTest 128 (rows70.getD 11 0) 65917831778551906822221425803264 60847229377638989216233539239936 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip70_12 : secondTest 128 (rows70.getD 12 0) 2671436812944331329143348323671875592 2658456070797994260072022082848825344 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip70_13 : secondTest 128 (rows70.getD 13 0) 134217728 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip70_14 : secondTest 128 (rows70.getD 14 0) 10633823966279326983230456482242756608 10633823966279326983230456482242756608 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip70_15 : secondTest 128 (rows70.getD 15 0) 3626777458843887524119040 3626777458843887524118528 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim70 : trimmed high70 kept70 active70 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip70_0
  · exact clip70_1
  · exact clip70_2
  · exact clip70_3
  · exact clip70_4
  · exact clip70_5
  · exact clip70_6
  · exact clip70_7
  · exact clip70_8
  · exact clip70_9
  · exact clip70_10
  · exact clip70_11
  · exact clip70_12
  · exact clip70_13
  · exact clip70_14
  · exact clip70_15

end T17.Maps.Walk
