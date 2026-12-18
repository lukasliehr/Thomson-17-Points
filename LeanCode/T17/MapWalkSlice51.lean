import T17.MapWalkBlocks
/-! Original block 51, with 849 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept51 : List ℕ := [0x206d64d001bfe0fcc370000001020007, 0x7f92, 0x48f00cc803fb0014006f9012fb006f80, 0xc000720030021ea236f8f48020020408, 0xfffffb7dfb3fcbfb7e00df00ddc00872, 0x6c5f4000000032c00001000cf6d6a7fe, 0x7d1e4e22a87eff1ddee3b4efdf9269a5, 0xe1fc3080303d3b40000a000000000010, 0x1f1f04001bebfca5c4860af, 0xfaf3e8fdc7b0410080001c7021e0f000, 0xf977b02d9b23fff01fdfc00281980ed9, 0x4003fc0050f6000d6f8aedeadeffc6f, 0x3fff89ef4dff7fffffffe2fc7deff700, 0x733bd7efbffd1478f0100e000000, 0x3049c6f0385a790100fc3de0200063, 0xc2df7bfcf29f8673ef715b605ffc006c]
theorem veto51_0 : veto 128 (rows51.getD 0 0) 43103300943657224592578428862359273479 = true := by decide +kernel
theorem veto51_1 : veto 128 (rows51.getD 1 0) 32658 = true := by decide +kernel
theorem veto51_2 : veto 128 (rows51.getD 2 0) 96950826178341943931987624271829561216 = true := by decide +kernel
theorem veto51_3 : veto 128 (rows51.getD 3 0) 255214087400256506874351288851317785608 = true := by decide +kernel
theorem veto51_4 : veto 128 (rows51.getD 4 0) 340282275490168622559466307859100207218 = true := by decide +kernel
theorem veto51_5 : veto 128 (rows51.getD 5 0) 144051189820546596265327979450787604478 = true := by decide +kernel
theorem veto51_6 : veto 128 (rows51.getD 6 0) 166310853152724150314839347848371399077 = true := by decide +kernel
theorem veto51_7 : veto 128 (rows51.getD 7 0) 300385741571751929818399815534420951056 = true := by decide +kernel
theorem veto51_8 : veto 128 (rows51.getD 8 0) 601970681021728847557058735 = true := by decide +kernel
theorem veto51_9 : veto 128 (rows51.getD 9 0) 333573452708406689497845075849708105728 = true := by decide +kernel
theorem veto51_10 : veto 128 (rows51.getD 10 0) 331599227593980950235696366073943690969 = true := by decide +kernel
theorem veto51_11 : veto 128 (rows51.getD 11 0) 5318204988317908584678378335340854383 = true := by decide +kernel
theorem veto51_12 : veto 128 (rows51.getD 12 0) 85068197083161848529394963137084520192 = true := by decide +kernel
theorem veto51_13 : veto 128 (rows51.getD 13 0) 2337218395125306671429682034900992 = true := by decide +kernel
theorem veto51_14 : veto 128 (rows51.getD 14 0) 250726626631445570582317346225913955 = true := by decide +kernel
theorem veto51_15 : veto 128 (rows51.getD 15 0) 259030628158693375172398267256937381996 = true := by decide +kernel

theorem served51 : Served high51 kept51 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto51_0
  · exact veto51_1
  · exact veto51_2
  · exact veto51_3
  · exact veto51_4
  · exact veto51_5
  · exact veto51_6
  · exact veto51_7
  · exact veto51_8
  · exact veto51_9
  · exact veto51_10
  · exact veto51_11
  · exact veto51_12
  · exact veto51_13
  · exact veto51_14
  · exact veto51_15

end T17.Maps.Walk
