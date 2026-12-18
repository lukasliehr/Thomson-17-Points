import T17.TreeUpperRaw

namespace T17.Upper
open T17.V34Batch
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

theorem rows_checked (i : Fin 11) : T17.Packed.Bern.checkRows (fun l k => T17.Packed.unpack
      (cols i.val (match k with | none => 0 | some j => j.val + 1)) l) (left i) (right i) = true := by
  fin_cases i
  · exact check_0
  · exact rows_6
  · exact rows_1
  · exact rows_2
  · exact rows_0
  · exact rows_4
  · exact check_6
  · exact rows_3
  · exact check_8
  · exact check_9
  · exact check_10

end T17.Upper
