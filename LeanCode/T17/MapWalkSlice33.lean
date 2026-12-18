import T17.MapWalkBlocks
/-! Original block 33, with 676 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept33 : List ℕ := [0x83001c0000000003902187c007008420, 0x5c00000c02e0000000000, 0x4c63714e7b600000000a48800000, 0xb051800027f9dcaccc404081f9bff3, 0x4e7770098e060000050000598, 0x76ebe67fd3fc5fadff3f44ed3fbffff0, 0x7c0104ffbf793dff3e5f3, 0x20c8ffc077e2eb3f81e6533b67f77ffe, 0x3f84082fd5f5b883dbf03fa03a01464, 0xa0c1d3f6dddc1388f000080000000000, 0x38113dc599cc0583cc21088d30fe16, 0x407dc7f3f2dfe0f423a7f6eeec000000, 0x70109ef1733dfc7607000601, 0x60050380000007c004ee00000000000, 0x53bf0e2081220f95dd00080203020810, 0x8]
theorem veto33_0 : veto 128 (rows33.getD 0 0) 174129435355292881662896559115403822112 = true := by decide +kernel
theorem veto33_1 : veto 128 (rows33.getD 1 0) 6951323516877890817884160 = true := by decide +kernel
theorem veto33_2 : veto 128 (rows33.getD 2 0) 1549341784651384828399680120422400 = true := by decide +kernel
theorem veto33_3 : veto 128 (rows33.getD 3 0) 915497263533155320715218066070945779 = true := by decide +kernel
theorem veto33_4 : veto 128 (rows33.getD 4 0) 388547552318395223988844365208 = true := by decide +kernel
theorem veto33_5 : veto 128 (rows33.getD 5 0) 158073768346167674904464070608299229168 = true := by decide +kernel
theorem veto33_6 : veto 128 (rows33.getD 6 0) 9369476013390918097036787 = true := by decide +kernel
theorem veto33_7 : veto 128 (rows33.getD 7 0) 43578942500183451704940430476539559934 = true := by decide +kernel
theorem veto33_8 : veto 128 (rows33.getD 8 0) 5276682060562133118078110705666495588 = true := by decide +kernel
theorem veto33_9 : veto 128 (rows33.getD 9 0) 213682891766500353510248694837793521664 = true := by decide +kernel
theorem veto33_10 : veto 128 (rows33.getD 10 0) 291118319113601845418752717402209814 = true := by decide +kernel
theorem veto33_11 : veto 128 (rows33.getD 11 0) 85723684364672112116264943974755598336 = true := by decide +kernel
theorem veto33_12 : veto 128 (rows33.getD 12 0) 34682414500978167803711325697 = true := by decide +kernel
theorem veto33_13 : veto 128 (rows33.getD 13 0) 7976995004254890457278129859018620928 = true := by decide +kernel
theorem veto33_14 : veto 128 (rows33.getD 14 0) 111317938879128564452717307429027710992 = true := by decide +kernel
theorem veto33_15 : veto 128 (rows33.getD 15 0) 8 = true := by decide +kernel

theorem served33 : Served high33 kept33 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto33_0
  · exact veto33_1
  · exact veto33_2
  · exact veto33_3
  · exact veto33_4
  · exact veto33_5
  · exact veto33_6
  · exact veto33_7
  · exact veto33_8
  · exact veto33_9
  · exact veto33_10
  · exact veto33_11
  · exact veto33_12
  · exact veto33_13
  · exact veto33_14
  · exact veto33_15

end T17.Maps.Walk
