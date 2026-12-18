import T17.MapWalkDash
import T17.MapWalkSlice57

/-! Original block 57, with 429 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active57 : List ℕ := [0xa00bee0781997ba3fee800066b700400, 0x5c0a030614575d00102f30bad91d4d01, 0x60158a00148602428e0424e03fffea5e, 0x100000000008101f3e021f1a8035, 0xb000007e080f20db7600000000040400, 0x52ca03d0000084000100000000027, 0x517483040100580000000000000000, 0xc71407011f008000000000000, 0x8000f080080400203e000080000, 0x2de0008004071e5b317c00005f806e00, 0x4000000220000000607587820841dc, 0x894000080e4150000c4b200001020, 0x28b2c2ea0d10000, 0x18000000000000000000000000000000, 0x20900800002eb0410000040, 0x518008fbf1a41079760c002380000000]
theorem clip57_0 : secondTest 128 (rows57.getD 0 0) 297892112431729602325924137905691821568 212738422399222345259553387923138151424 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip57_1 : secondTest 128 (rows57.getD 1 0) 122507439195378360368856479782221466881 122340959909690710548015337309378268417 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip57_2 : secondTest 128 (rows57.getD 2 0) 149026912066423162133646601075369700063 127717724808258166038189804017388874334 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip57_3 : secondTest 128 (rows57.getD 3 0) 324518553658575462451157709587517 324518553658575462451153414553653 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip57_4 : secondTest 128 (rows57.getD 4 0) 244910268208613395518988539734979249160 233944137243387839558308759450811630592 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip57_5 : secondTest 128 (rows57.getD 5 0) 37251199416892500516125106006655015 26866605699822845223026520236228647 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip57_6 : secondTest 128 (rows57.getD 6 0) 1098101306196621700599364376709038216 422939185183784588726846228587872256 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip57_7 : secondTest 128 (rows57.getD 7 0) 2597293911189841318330645218590720 985787656769376185177851559936 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip57_8 : secondTest 128 (rows57.getD 8 0) 162263933661059979266527832047616 162263928778133035979306091151360 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip57_9 : secondTest 128 (rows57.getD 9 0) 82246033342758233062182788033260056192 60978344449084363368533965346606968320 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip57_10 : secondTest 128 (rows57.getD 10 0) 337499296462419441754252225926414845 332306999603884614123460858737082844 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip57_11 : secondTest 128 (rows57.getD 11 0) 44540171645443382468079663624228904 44540171645438660101596793979015200 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip57_12 : secondTest 128 (rows57.getD 12 0) 264565237897822240 183288788616806400 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip57_13 : secondTest 128 (rows57.getD 13 0) 31901471898837980949691369446728269824 31901471898837980949691369446728269824 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip57_14 : secondTest 128 (rows57.getD 14 0) 85070593003544200216873195317491662912 629852713203284587478777920 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip57_15 : secondTest 128 (rows57.getD 15 0) 150888410058990657016740991899969529877 108332263876800492935159296499560480768 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim57 : trimmed high57 kept57 active57 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip57_0
  · exact clip57_1
  · exact clip57_2
  · exact clip57_3
  · exact clip57_4
  · exact clip57_5
  · exact clip57_6
  · exact clip57_7
  · exact clip57_8
  · exact clip57_9
  · exact clip57_10
  · exact clip57_11
  · exact clip57_12
  · exact clip57_13
  · exact clip57_14
  · exact clip57_15

end T17.Maps.Walk
