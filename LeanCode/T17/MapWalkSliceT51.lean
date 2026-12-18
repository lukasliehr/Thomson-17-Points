import T17.MapWalkDash
import T17.MapWalkSlice51

/-! Original block 51, with 700 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active51 : List ℕ := [0x206d600001bfe0dcc370000000000007, 0x3980, 0x40e00cc003780014000e9010fb006f80, 0xc000720010000ea23698700020020008, 0xfffffb7dfb3e4bfb7c00db009dc00832, 0x685b0000000030400000000cf6d487de, 0x681e4e22807eb7159ae3944fdd926884, 0xa1e02000303529400002000000000010, 0x1f1d00001be9fc8584060af, 0xfaf3e8fdc7b041000000187021e0f000, 0xf977b0081803fff01edfc00281980ed9, 0x4003fc0050e200096e8aeda2dafe82f, 0x37ff89e745fd7e17b7ffe0fc7965f700, 0x733bc7cfbefc1468401006000000, 0x304186a03800190000f435e0000062, 0xc29e31fcc29f8673ef705b605efc0068]
theorem clip51_0 : secondTest 128 (rows51.getD 0 0) 43103300943657224592578428862359273479 43103203334561006428618703257489899527 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip51_1 : secondTest 128 (rows51.getD 1 0) 32658 14720 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip51_2 : secondTest 128 (rows51.getD 2 0) 96950826178341943931987624271829561216 86233924828342390310189159596750303104 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip51_3 : secondTest 128 (rows51.getD 3 0) 255214087400256506874351288851317785608 255214087390350493150538124196397056008 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip51_4 : secondTest 128 (rows51.getD 4 0) 340282275490168622559466307859100207218 340282275490166809170592766328142039090 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip51_5 : secondTest 128 (rows51.getD 5 0) 144051189820546596265327979450787604478 138712210575758147950375007951177156574 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip51_6 : secondTest 128 (rows51.getD 6 0) 166310853152724150314839347848371399077 138397065228861176428144925363181611140 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip51_7 : secondTest 128 (rows51.getD 7 0) 300385741571751929818399815534420951056 215169430869710122117239454162789335056 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip51_8 : secondTest 128 (rows51.getD 8 0) 601970681021728847557058735 601818384702621108469260463 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip51_9 : secondTest 128 (rows51.getD 9 0) 333573452708406689497845075849708105728 333573452708406689488621699414806818816 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip51_10 : secondTest 128 (rows51.getD 10 0) 331599227593980950235696366073943690969 331599224621957715295019945382242684633 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip51_11 : secondTest 128 (rows51.getD 11 0) 5318204988317908584678378335340854383 5318204988316397422787670411486160943 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip51_12 : secondTest 128 (rows51.getD 12 0) 85068197083161848529394963137084520192 74434372480578914494640559158251091712 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip51_13 : secondTest 128 (rows51.getD 13 0) 2337218395125306671429682034900992 2337213404674782484316391684964352 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip51_14 : secondTest 128 (rows51.getD 14 0) 250726626631445570582317346225913955 250559271992987874650758514741346402 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip51_15 : secondTest 128 (rows51.getD 15 0) 259030628158693375172398267256937381996 258691627949722660681507568125159932008 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim51 : trimmed high51 kept51 active51 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip51_0
  · exact clip51_1
  · exact clip51_2
  · exact clip51_3
  · exact clip51_4
  · exact clip51_5
  · exact clip51_6
  · exact clip51_7
  · exact clip51_8
  · exact clip51_9
  · exact clip51_10
  · exact clip51_11
  · exact clip51_12
  · exact clip51_13
  · exact clip51_14
  · exact clip51_15

end T17.Maps.Walk
