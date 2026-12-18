import T17.MapWalkDash
import T17.MapWalkSlice27

/-! Original block 27, with 221 possible rows after exact score filtering. -/
namespace T17.Maps.Walk
set_option maxHeartbeats 0
set_option maxRecDepth 24000
set_option Elab.async false

def active27 : List ℕ := [0xe076403500e4499a38e3c11600b, 0x6e00230002300000000047802200000, 0x71b0583340f270c17382286f980200, 0x10000000005c8228e011401b8000, 0x400000400001008300000000000001, 0x10000000000200000010444, 0x18000000000000000000000000000, 0x222281040800000040, 0x85228000081020000c0000000c200, 0x60000000620800000400008d400008, 0x15008000, 0x0, 0x0, 0xb4001001800000000000000000000, 0x7075200000a840000030050001e00, 0x2008002d0001a1022000000000001040]
theorem clip27_0 : secondTest 128 (rows27.getD 0 0) 21933872432263196597912641615563153627 284539284094535345857677182984203 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip27_1 : secondTest 128 (rows27.getD 1 0) 9138567968551007339976152598151626752 9138486838834617017929242858632511488 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip27_2 : secondTest 128 (rows27.getD 2 0) 3269531416253510637125767128791122432 590306237045231117288022896876716544 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip27_3 : secondTest 128 (rows27.getD 3 0) 85737518081279425753895022178982658048 324518553660133206230525992992768 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip27_4 : secondTest 128 (rows27.getD 4 0) 1038459391516428756164184684902747137 332307018753274328598063852069847041 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip27_5 : secondTest 128 (rows27.getD 5 0) 166199145118306130009588452345054308 309485009821380253096936516 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip27_6 : secondTest 128 (rows27.getD 6 0) 8151581549426641190661646664002174984 7788445287802241442795744493830144 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip27_7 : secondTest 128 (rows27.getD 7 0) 5067817665502911662246593088 629675571407816228928 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip27_8 : secondTest 128 (rows27.getD 8 0) 21313458923775667725254720631286711040 43204701582887850746500824881480192 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip27_9 : secondTest 128 (rows27.getD 9 0) 498460498552438666267830985614065752 498460498537855961594150166164668424 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip27_10 : secondTest 128 (rows27.getD 10 0) 352354400 352354304 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip27_11 : secondTest 128 (rows27.getD 11 0) 288230376151711744 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip27_12 : secondTest 128 (rows27.getD 12 0) 0 0 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip27_13 : secondTest 128 (rows27.getD 13 0) 5396095223314796461000107752230486016 58413418915693544756056777440624640 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip27_14 : secondTest 128 (rows27.getD 14 0) 203946125293455077003288241382629312 36494551586345183403413501657488896 = true := by rw [← trimTest_eq]; decide +kernel
theorem clip27_15 : secondTest 128 (rows27.getD 15 0) 79815992142317347389535958346695184448 42576837805254868961867949407769464896 = true := by rw [← trimTest_eq]; decide +kernel

theorem trim27 : trimmed high27 kept27 active27 := by
  intro i hi
  have he : i < 16 := hi
  interval_cases i
  · exact clip27_0
  · exact clip27_1
  · exact clip27_2
  · exact clip27_3
  · exact clip27_4
  · exact clip27_5
  · exact clip27_6
  · exact clip27_7
  · exact clip27_8
  · exact clip27_9
  · exact clip27_10
  · exact clip27_11
  · exact clip27_12
  · exact clip27_13
  · exact clip27_14
  · exact clip27_15

end T17.Maps.Walk
