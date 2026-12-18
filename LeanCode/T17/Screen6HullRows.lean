import T17.Screen6HullRow0
import T17.Screen6HullRow1
import T17.Screen6HullRow2
import T17.Screen6HullRow4
import T17.Screen6HullRow5
import T17.Screen6HullRow9
import T17.Screen6HullData
namespace T17.PriceHull
set_option maxRecDepth 8192
set_option maxHeartbeats 26000000
set_option Elab.async false

theorem rows_checked (i : Fin 11) : T17.Packed.Bern.checkRows (fun l k => T17.Packed.unpack
      (cols i.val (match k with | none => 0 | some j => j.val + 1)) l) (left i) (right i) = true := by
  fin_cases i
  · exact check_0
  · exact check_1
  · exact check_2
  · exact V34Batch.rows_0
  · exact check_4
  · exact check_5
  · exact V34Batch.rows_1
  · exact V34Batch.rows_6
  · exact Screen5.check_0
  · exact check_9
  · exact V34Batch.rows_2

end T17.PriceHull
