import T17.PackedV34Data
import T17.PackedColumns

namespace T17.V34Batch
open T17.Packed T17.Trees
set_option maxHeartbeats 8000000

theorem columns_checked : ∀ p : Pair, ∀ k : Option (Fin 5), columnOK 384 (input p k) = true := by
  decide +kernel

theorem table_budget (p : Pair) (j : ℕ) (hj : j < table.size) (k : Option (Fin 5)) :
    |table.coeff p j k| ≤ 2^28 :=
  column_bound (columns_checked p k) hj

theorem table_columns (p : Pair) : table.column p = col table.size (table.coeff p) :=
  funext fun k => column_sum (columns_checked p k)

end T17.V34Batch
