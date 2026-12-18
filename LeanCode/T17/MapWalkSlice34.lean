import T17.MapWalkBlocks
/-! Original block 34, with 316 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept34 : List ℕ := [0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1800808320b0320000000000000000, 0x4100, 0x2c2600000000000000, 0x22000000000000000b032000000000, 0xc8000c00000000284080000000000040, 0xf0036085808644145cc2466000000010, 0x8c01800005ca8486bcfcea7cfbac0fc3, 0x7f017f72fdc85831083ab73e7379fe4, 0xb000000021c779e4339feb5fcfbfff3f, 0x20867d058c787c5e7b001f0e6001e043]
theorem veto34_0 : veto 128 (rows34.getD 0 0) 0 = true := by decide +kernel
theorem veto34_1 : veto 128 (rows34.getD 1 0) 0 = true := by decide +kernel
theorem veto34_2 : veto 128 (rows34.getD 2 0) 0 = true := by decide +kernel
theorem veto34_3 : veto 128 (rows34.getD 3 0) 0 = true := by decide +kernel
theorem veto34_4 : veto 128 (rows34.getD 4 0) 0 = true := by decide +kernel
theorem veto34_5 : veto 128 (rows34.getD 5 0) 0 = true := by decide +kernel
theorem veto34_6 : veto 128 (rows34.getD 6 0) 124625306391691660582004765099032576 = true := by decide +kernel
theorem veto34_7 : veto 128 (rows34.getD 7 0) 16640 = true := by decide +kernel
theorem veto34_8 : veto 128 (rows34.getD 8 0) 814394927816661532672 = true := by decide +kernel
theorem veto34_9 : veto 128 (rows34.getD 9 0) 176538093190184139373136535911137280 = true := by decide +kernel
theorem veto34_10 : veto 128 (rows34.getD 10 0) 265845842545898419143323977186912763968 = true := by decide +kernel
theorem veto34_11 : veto 128 (rows34.getD 11 0) 319032253567399377750817112725089419280 = true := by decide +kernel
theorem veto34_12 : veto 128 (rows34.getD 12 0) 186099707856968278350502126486685487043 = true := by decide +kernel
theorem veto34_13 : veto 128 (rows34.getD 13 0) 10551233296132184387259220141220012004 = true := by decide +kernel
theorem veto34_14 : veto 128 (rows34.getD 14 0) 233944127268599350809199767729844780863 = true := by decide +kernel
theorem veto34_15 : veto 128 (rows34.getD 15 0) 43233599384975803654912595911621337155 = true := by decide +kernel

theorem served34 : Served high34 kept34 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto34_0
  · exact veto34_1
  · exact veto34_2
  · exact veto34_3
  · exact veto34_4
  · exact veto34_5
  · exact veto34_6
  · exact veto34_7
  · exact veto34_8
  · exact veto34_9
  · exact veto34_10
  · exact veto34_11
  · exact veto34_12
  · exact veto34_13
  · exact veto34_14
  · exact veto34_15

end T17.Maps.Walk
