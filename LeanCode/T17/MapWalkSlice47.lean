import T17.MapWalkBlocks
/-! Original block 47, with 312 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept47 : List ℕ := [0x80f88002010018046000226936688244, 0x600304814000100000411110, 0x400400900200100000000, 0x4400022000080009220000000000000, 0x2220000000000, 0xc0, 0x100800000000a24008020000000000, 0x31800010200020640000000, 0x79820040008d004640000001210039a0, 0x304fd94069e02901f16307ef0642011, 0x6c400000000604000000036000000000, 0xdde05b400d40106000640302b3002401, 0x1000011080c100001000000000008006, 0xc0000004552140030018205936100, 0x400ac1d810c03f9c101f1c19b0800c00, 0x2000206880000000103de1685e4a107]
theorem veto47_0 : veto 128 (rows47.getD 0 0) 171431469388581059853227284338752127556 = true := by decide +kernel
theorem veto47_1 : veto 128 (rows47.getD 1 0) 29714208994015591082833809680 = true := by decide +kernel
theorem veto47_2 : veto 128 (rows47.getD 2 0) 4836884518632769118535680 = true := by decide +kernel
theorem veto47_3 : veto 128 (rows47.getD 3 0) 5649221675844022418267881430065348608 = true := by decide +kernel
theorem veto47_4 : veto 128 (rows47.getD 4 0) 600333348765696 = true := by decide +kernel
theorem veto47_5 : veto 128 (rows47.getD 5 0) 192 = true := by decide +kernel
theorem veto47_6 : veto 128 (rows47.getD 6 0) 83239009013389448406359477489500160 = true := by decide +kernel
theorem veto47_7 : veto 128 (rows47.getD 7 0) 957469267725647794019500032 = true := by decide +kernel
theorem veto47_8 : veto 128 (rows47.getD 8 0) 161511591152357208962436658700111329696 = true := by decide +kernel
theorem veto47_9 : veto 128 (rows47.getD 9 0) 4013596352234595354696091027076554769 = true := by decide +kernel
theorem veto47_10 : veto 128 (rows47.getD 10 0) 143888930543724415686220737239828135936 = true := by decide +kernel
theorem veto47_11 : veto 128 (rows47.getD 11 0) 294924312338755296224370506645224039425 = true := by decide +kernel
theorem veto47_12 : veto 128 (rows47.getD 12 0) 21267669522466261787831452140537151494 = true := by decide +kernel
theorem veto47_13 : veto 128 (rows47.getD 13 0) 62307562386221416095764610936955136 = true := by decide +kernel
theorem veto47_14 : veto 128 (rows47.getD 14 0) 85126446322340746298067403159250144256 = true := by decide +kernel
theorem veto47_15 : veto 128 (rows47.getD 15 0) 2658497073847975470510563130182246663 = true := by decide +kernel

theorem served47 : Served high47 kept47 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto47_0
  · exact veto47_1
  · exact veto47_2
  · exact veto47_3
  · exact veto47_4
  · exact veto47_5
  · exact veto47_6
  · exact veto47_7
  · exact veto47_8
  · exact veto47_9
  · exact veto47_10
  · exact veto47_11
  · exact veto47_12
  · exact veto47_13
  · exact veto47_14
  · exact veto47_15

end T17.Maps.Walk
