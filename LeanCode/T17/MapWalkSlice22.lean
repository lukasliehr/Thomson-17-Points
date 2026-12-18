import T17.MapWalkBlocks
/-! Original block 22, with 432 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept22 : List ℕ := [0xe403d0b00f7d5343e3e05802d8043aef, 0xc0580c6c00003f580400c2800cfebe71, 0xfb400, 0x8000040200000000000000, 0x0, 0x8008000000000000000000000000, 0x100040020000000, 0x800680000000000000012000000000, 0x28818000000103909008002cc01f8000, 0x800a02040200388008000000000000, 0x10000088fc120c78280d0c13, 0xa203ffbfdc07fe78d93180886c000221, 0x3e83e43f79d5df60ff0f860ff0364bf0, 0xd080000000000000001da0dfaf303c0b, 0x181be022580006c000002101200006, 0x1027d5f201602cfa07ec3fac0577b0fc]
theorem veto22_0 : veto 128 (rows22.getD 0 0) 303083792619684369646467355532341820143 = true := by decide +kernel
theorem veto22_1 : veto 128 (rows22.getD 1 0) 255668949259812006922125530226029936241 = true := by decide +kernel
theorem veto22_2 : veto 128 (rows22.getD 2 0) 1029120 = true := by decide +kernel
theorem veto22_3 : veto 128 (rows22.getD 3 0) 154742578841764017276452864 = true := by decide +kernel
theorem veto22_4 : veto 128 (rows22.getD 4 0) 0 = true := by decide +kernel
theorem veto22_5 : veto 128 (rows22.getD 5 0) 2596782254567527928965996516212736 = true := by decide +kernel
theorem veto22_6 : veto 128 (rows22.getD 6 0) 72061992621309952 = true := by decide +kernel
theorem veto22_7 : veto 128 (rows22.getD 7 0) 664745833554881672309660424224112640 = true := by decide +kernel
theorem veto22_8 : veto 128 (rows22.getD 8 0) 53841522274578120853675737071610724352 = true := by decide +kernel
theorem veto22_9 : veto 128 (rows22.getD 9 0) 664816981685178414852719687392821248 = true := by decide +kernel
theorem veto22_10 : veto 128 (rows22.getD 10 0) 4951762684062309081441700883 = true := by decide +kernel
theorem veto22_11 : veto 128 (rows22.getD 11 0) 215355699422856313645528508932586209825 = true := by decide +kernel
theorem veto22_12 : veto 128 (rows22.getD 12 0) 83096956045602959783836297467316816880 = true := by decide +kernel
theorem veto22_13 : veto 128 (rows22.getD 13 0) 277144037121154959500452111725353778187 = true := by decide +kernel
theorem veto22_14 : veto 128 (rows22.getD 14 0) 125180507401413583965141784839847942 = true := by decide +kernel
theorem veto22_15 : veto 128 (rows22.getD 15 0) 21474486836928172786630116145586745596 = true := by decide +kernel

theorem served22 : Served high22 kept22 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto22_0
  · exact veto22_1
  · exact veto22_2
  · exact veto22_3
  · exact veto22_4
  · exact veto22_5
  · exact veto22_6
  · exact veto22_7
  · exact veto22_8
  · exact veto22_9
  · exact veto22_10
  · exact veto22_11
  · exact veto22_12
  · exact veto22_13
  · exact veto22_14
  · exact veto22_15

end T17.Maps.Walk
