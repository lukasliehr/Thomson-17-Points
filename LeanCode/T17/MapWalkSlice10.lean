import T17.MapWalkBlocks
/-! Original block 10, with 155 rows retained from 2048.
Every other row is eliminated by the six-level obstruction. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def kept10 : List ℕ := [0x81001180500000000000000000000000, 0x1808c438000000000000000000000000, 0x944022121000000000001181420118cf, 0x4814400000000a8110, 0x0, 0x201000000000000000000000000000, 0x2308208, 0x9c1000000000000000000008c2082000, 0x1148020000000008c71830463, 0x1300000060400001d10, 0x1000881901802800cc16600000048058, 0x20000000000000000000001, 0xd60000000031e00000200000000, 0x15b200330da04000, 0x0, 0x0]
theorem veto10_0 : veto 128 (rows10.getD 0 0) 171470766423181012294531135351044440064 = true := by decide +kernel
theorem veto10_1 : veto 128 (rows10.getD 1 0) 31946990062765676096925612317075308544 = true := by decide +kernel
theorem veto10_2 : veto 128 (rows10.getD 2 0) 197058741408098987728683427923348232399 = true := by decide +kernel
theorem veto10_3 : veto 128 (rows10.getD 3 0) 1329624739586356445456 = true := by decide +kernel
theorem veto10_4 : veto 128 (rows10.getD 4 0) 0 = true := by decide +kernel
theorem veto10_5 : veto 128 (rows10.getD 5 0) 166478018026772910839759038555619328 = true := by decide +kernel
theorem veto10_6 : veto 128 (rows10.getD 6 0) 36733448 = true := by decide +kernel
theorem veto10_7 : veto 128 (rows10.getD 7 0) 207442644092183433415050389382616326144 = true := by decide +kernel
theorem veto10_8 : veto 128 (rows10.getD 8 0) 85572756331329363934248633443 = true := by decide +kernel
theorem veto10_9 : veto 128 (rows10.getD 9 0) 5607810205021953334544 = true := by decide +kernel
theorem veto10_10 : veto 128 (rows10.getD 10 0) 21270408321433229874344389204496384088 = true := by decide +kernel
theorem veto10_11 : veto 128 (rows10.getD 11 0) 618970019642690137449562113 = true := by decide +kernel
theorem veto10_12 : veto 128 (rows10.getD 12 0) 271277228448898593880345342377984 = true := by decide +kernel
theorem veto10_13 : veto 128 (rows10.getD 13 0) 1563312239922921472 = true := by decide +kernel
theorem veto10_14 : veto 128 (rows10.getD 14 0) 0 = true := by decide +kernel
theorem veto10_15 : veto 128 (rows10.getD 15 0) 0 = true := by decide +kernel

theorem served10 : Served high10 kept10 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact veto10_0
  · exact veto10_1
  · exact veto10_2
  · exact veto10_3
  · exact veto10_4
  · exact veto10_5
  · exact veto10_6
  · exact veto10_7
  · exact veto10_8
  · exact veto10_9
  · exact veto10_10
  · exact veto10_11
  · exact veto10_12
  · exact veto10_13
  · exact veto10_14
  · exact veto10_15

end T17.Maps.Walk
