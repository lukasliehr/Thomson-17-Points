import T17.MapWalkDash
import T17.MapWalkSlice10

/-! Original block 10, with 99 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active10 : List ℕ := [0x80000000400000000000000000000000, 0x18084438000000000000000000000000, 0x90400210100000000000008142010886, 0x814400000000a8010, 0x0, 0x201000000000000000000000000000, 0x2108208, 0x9c100000000000000000000002000000, 0x1148020000000008421020421, 0x1300000060400001d10, 0x8011018020004000600000040010, 0x0, 0x560000000011800000000000000, 0x10b2003205800000, 0x0, 0x0]
theorem clip10_0 : secondTest 128 (rows10.getD 0 0) 171470766423181012294531135351044440064 170141183480276272360253388114270093312 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip10_1 : secondTest 128 (rows10.getD 1 0) 31946990062765676096925612317075308544 31944393914336408683111347068910698496 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip10_2 : secondTest 128 (rows10.getD 2 0) 197058741408098987728683427923348232399 191741180229395682355085939491400124550 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip10_3 : secondTest 128 (rows10.getD 3 0) 1329624739586356445456 149033118868945141776 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip10_4 : secondTest 128 (rows10.getD 4 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip10_5 : secondTest 128 (rows10.getD 5 0) 166478018026772910839759038555619328 166478018026772910839759038555619328 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip10_6 : secondTest 128 (rows10.getD 6 0) 36733448 34636296 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip10_7 : secondTest 128 (rows10.getD 7 0) 207442644092183433415050389382616326144 207442644092183433415050389345034829824 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip10_8 : secondTest 128 (rows10.getD 8 0) 85572756331329363934248633443 85572756331329363898538263585 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip10_9 : secondTest 128 (rows10.getD 9 0) 5607810205021953334544 5607810205021953334544 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip10_10 : secondTest 128 (rows10.getD 10 0) 21270408321433229874344389204496384088 2597495772408791379265341689692176 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip10_11 : secondTest 128 (rows10.getD 11 0) 618970019642690137449562113 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip10_12 : secondTest 128 (rows10.getD 12 0) 271277228448898593880345342377984 109017951619647904655047095484416 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip10_13 : secondTest 128 (rows10.getD 13 0) 1563312239922921472 1203024265301983232 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip10_14 : secondTest 128 (rows10.getD 14 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip10_15 : secondTest 128 (rows10.getD 15 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim10 : trimmed high10 kept10 active10 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip10_0
  · exact clip10_1
  · exact clip10_2
  · exact clip10_3
  · exact clip10_4
  · exact clip10_5
  · exact clip10_6
  · exact clip10_7
  · exact clip10_8
  · exact clip10_9
  · exact clip10_10
  · exact clip10_11
  · exact clip10_12
  · exact clip10_13
  · exact clip10_14
  · exact clip10_15

end T17.Maps.Walk
