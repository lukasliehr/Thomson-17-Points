import T17.MapWalkDash
import T17.MapWalkSlice41

/-! Original block 41, with 148 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active41 : List ℕ := [0x0, 0x0, 0x100000000, 0x40000000000000040000000000000, 0x20000f620000000, 0xa00000000, 0x9b800000100000000000000000000, 0xc00000d8000000000000000000000000, 0x4004dd90031600000000000000000020, 0x400017b6009bb2001000000006400076, 0x9b8020, 0x5b300002000000000000000000000000, 0x802000000000000000000000f601601, 0x8001d802814805948000000000000041, 0x24020800300000000854f8248026, 0xe980002000000000000000000040380]
theorem clip41_0 : secondTest 128 (rows41.getD 0 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip41_1 : secondTest 128 (rows41.getD 1 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip41_2 : secondTest 128 (rows41.getD 2 0) 12884901888 4294967296 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip41_3 : secondTest 128 (rows41.getD 3 0) 2720763553872249686591366511875588096 20769187434139310532136383826362368 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip41_4 : secondTest 128 (rows41.getD 4 0) 432346621326393344 144116245174681600 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip41_5 : secondTest 128 (rows41.getD 5 0) 18889465931539784138752 42949672960 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip41_6 : secondTest 128 (rows41.getD 6 0) 50462635104765688391312423771963392 50462635095094281834395390374313984 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip41_7 : secondTest 128 (rows41.getD 7 0) 267174844266051193534762139321842532352 255211792303986950678627875779319431168 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip41_8 : secondTest 128 (rows41.getD 8 0) 255247470967502662663997023237974261792 85095854740001615647081636704139870240 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip41_9 : secondTest 128 (rows41.getD 9 0) 106340019285967946011577227537029267575 85071072645369301534799984493359792246 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip41_10 : secondTest 128 (rows41.getD 10 0) 10190880 10190880 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip41_11 : secondTest 128 (rows41.getD 11 0) 121873592021985799125396485026541993984 121208978024093341188944581496401821696 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip41_12 : secondTest 128 (rows41.getD 12 0) 10644208559996396638487517475159152193 10644208559996396638487517475159152129 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip41_13 : secondTest 128 (rows41.getD 13 0) 170151406008289752660976019313501667395 170150756956269115625795758465749090369 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip41_14 : secondTest 128 (rows41.getD 14 0) 86400550053775066232028681035441274918 730327678163240825884741936119846 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip41_15 : secondTest 128 (rows41.getD 15 0) 63429098602124819967223302743226844032 19398421221942441048718609473054442368 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim41 : trimmed high41 kept41 active41 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip41_0
  · exact clip41_1
  · exact clip41_2
  · exact clip41_3
  · exact clip41_4
  · exact clip41_5
  · exact clip41_6
  · exact clip41_7
  · exact clip41_8
  · exact clip41_9
  · exact clip41_10
  · exact clip41_11
  · exact clip41_12
  · exact clip41_13
  · exact clip41_14
  · exact clip41_15

end T17.Maps.Walk
