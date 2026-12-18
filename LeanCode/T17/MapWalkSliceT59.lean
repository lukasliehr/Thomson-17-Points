import T17.MapWalkDash
import T17.MapWalkSlice59

/-! Original block 59, with 351 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active59 : List ℕ := [0x40000432651a05070000006c1800be, 0x780f7b3f61404027080800002021002, 0xde315cc4000001000c00000039cdaaa, 0x1ddfe0a00300541882c048000000000, 0x11000000321658000062e28296600, 0x13200400000000000000000000, 0x1a000, 0x4009000000000000000000000, 0x391c800001e1010010000000000000, 0x1b0a6004004200000000004020006000, 0x82b02c98378381c40000000418404160, 0x3766333ee9510ec00000002501800200, 0x10000000000e8425200006c8cb6009, 0x0, 0x78be9a020404c3358586201660c00000, 0x4100826d44508000006d18000000506]
theorem clip59_0 : secondTest 128 (rows59.getD 0 0) 332307331455353904167422384194191550 332307331455353898398311261532586174 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip59_1 : secondTest 128 (rows59.getD 1 0) 95382325007601486719451751943039291394 9974233981557570929598916350116499458 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip59_2 : secondTest 128 (rows59.getD 2 0) 18459057445045182738197719198952381098 18459057445045182738197719198948186794 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip59_3 : secondTest 128 (rows59.getD 3 0) 2648031942285883246934936618195222544 2481878125900118705764609261972750336 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip59_4 : secondTest 128 (rows59.getD 4 0) 5516815415977742252622790143864320 5516815415977742252622514997519872 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip59_5 : secondTest 128 (rows59.getD 5 0) 34791081371186162621315083665408 1515243443788583914993226874880 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip59_6 : secondTest 128 (rows59.getD 6 0) 16885760 106496 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip59_7 : secondTest 128 (rows59.getD 7 0) 475581746029838200296011988992 317086735375081856975333490688 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip59_8 : secondTest 128 (rows59.getD 8 0) 306943845741563999628311601671569408 296538969612460724162828760111906816 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip59_9 : secondTest 128 (rows59.getD 9 0) 36631005616849540152800721665198678400 35943026283092466566200710702106173440 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip59_10 : secondTest 128 (rows59.getD 10 0) 258805749422082398917161761707072307556 173714388185025113605175876938765451616 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip59_11 : secondTest 128 (rows59.getD 11 0) 73639653769868932946678693557790835200 73638193434984787482067859512770953728 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip59_12 : secondTest 128 (rows59.getD 12 0) 88335103075809204271345037478682633 83076749736625792832604053757976585 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip59_13 : secondTest 128 (rows59.getD 13 0) 638777060271256221847948103680 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip59_14 : secondTest 128 (rows59.getD 14 0) 160829326904453236660630434957544652800 160497019548090506974978451813408178176 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip59_15 : secondTest 128 (rows59.getD 15 0) 6064768078818373780745301300353172774 5400154068517501231692282452485604614 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim59 : trimmed high59 kept59 active59 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip59_0
  · exact clip59_1
  · exact clip59_2
  · exact clip59_3
  · exact clip59_4
  · exact clip59_5
  · exact clip59_6
  · exact clip59_7
  · exact clip59_8
  · exact clip59_9
  · exact clip59_10
  · exact clip59_11
  · exact clip59_12
  · exact clip59_13
  · exact clip59_14
  · exact clip59_15

end T17.Maps.Walk
