import T17.PackedV34Root
import T17.PackedV34Proof

namespace T17.V34Batch

/-- The degree-five v34 price tree excludes every admissible tuple whose
136 scalar products lie in its rational product box. -/
theorem v34 {Y : Config} (hy : admissible Y) (h : domain Y) :
    U < energy Y :=
  excludes hy table_sound (domain_root hy h)

theorem no_minimizer {Y : Config} (hy : admissible Y) (he : energy Y ≤ U) :
    ¬ domain Y :=
  fun h => not_lt_of_ge he (v34 hy h)

end T17.V34Batch
