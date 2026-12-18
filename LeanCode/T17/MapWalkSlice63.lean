import T17.MapWalkBlocks
/-! Original block 63, with 684 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept63 : List ℕ := [0xedf8201200001f750029d76e234b06ff, 0x607fdc0279e6042f46607e948003a1, 0xca1980c800000030004600833980, 0xa079c0814010911a10002403018c4530, 0xfbc140010603e00385820000000008af, 0x5200055f7bf8b08ec34780e000001ac, 0x6b3dfd869ed0dfa4b9863a3f350d0600, 0x4724e74cecc7bbf0d4ffd6f3bb00887f, 0x404bce93e37cc3f613444, 0x3c6bd9601e818000204180220140000, 0xbb7710040c108640003f22fccc41000, 0xec010cf0021e057c3e00607e39cdf407, 0x61b91e06c36f887abd11fa3f18600000, 0x80080000020882e500e04001d2499148, 0x100042404812018f2008bcc8a880100a, 0x2320008000008c40000807b1c9580]
theorem veto63_0 : veto 128 (rows63.getD 0 0) 316315375085156089791931282297023301375 = true := by decide +kernel
theorem veto63_1 : veto 128 (rows63.getD 1 0) 501053795401096617937652373939815329 = true := by decide +kernel
theorem veto63_2 : veto 128 (rows63.getD 2 0) 4099067299866915102682914610166144 = true := by decide +kernel
theorem veto63_3 : veto 128 (rows63.getD 3 0) 213308651708373187934070508720229205296 = true := by decide +kernel
theorem veto63_4 : veto 128 (rows63.getD 4 0) 334639638391015496763772989215078353071 = true := by decide +kernel
theorem veto63_5 : veto 128 (rows63.getD 5 0) 6812300289465866392054765146188284332 = true := by decide +kernel
theorem veto63_6 : veto 128 (rows63.getD 6 0) 142549267772711267918698720248690705920 = true := by decide +kernel
theorem veto63_7 : veto 128 (rows63.getD 7 0) 94566801718875001471794832208310601855 = true := by decide +kernel
theorem veto63_8 : veto 128 (rows63.getD 8 0) 4858077539208062444844100 = true := by decide +kernel
theorem veto63_9 : veto 128 (rows63.getD 9 0) 5019604025574179931434019910243844096 = true := by decide +kernel
theorem veto63_10 : veto 128 (rows63.getD 10 0) 15573990211071563632079953399990456320 = true := by decide +kernel
theorem veto63_11 : veto 128 (rows63.getD 11 0) 313703261706428191774340591966558745607 = true := by decide +kernel
theorem veto63_12 : veto 128 (rows63.getD 12 0) 129896299518107279605754075647611764736 = true := by decide +kernel
theorem veto63_13 : veto 128 (rows63.getD 13 0) 170182721835966769910925441562080547144 = true := by decide +kernel
theorem veto63_14 : veto 128 (rows63.getD 14 0) 21268991664499584624075595532357079050 = true := by decide +kernel
theorem veto63_15 : veto 128 (rows63.getD 15 0) 11398716673132479046260477952562560 = true := by decide +kernel

theorem served63 : Served high63 kept63 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto63_0
  · exact veto63_1
  · exact veto63_2
  · exact veto63_3
  · exact veto63_4
  · exact veto63_5
  · exact veto63_6
  · exact veto63_7
  · exact veto63_8
  · exact veto63_9
  · exact veto63_10
  · exact veto63_11
  · exact veto63_12
  · exact veto63_13
  · exact veto63_14
  · exact veto63_15

end T17.Maps.Walk
