import T17.GroupReplay
import T17.PackedLeaf
import T17.LabelsPilot

/-!
# C17. Composing a finite stack certificate with the pricing test
Every cut acts on a box produced by the actual preceding operations, and
both halves are passed on. A candidate that survives the two contractions
cannot be lost, even at a common endpoint of two cells.
-/
namespace T17.Grouped
open Trees Packed
noncomputable section

structure Pricing (Y : Config) (p : Forest) where
  degree : ℕ
  allowed : degree ≤ 8
  table : Table degree
  grid : Grid
  validTable : table.Sound grid
  first : Contains grid (chords Y) full
  trim : Box → Option Box
  angular : Box → Option Box
  trim_ok : Retains grid (chords Y) trim
  angular_ok : Retains grid (chords Y) angular
  angles : Bool
  runs : Replay ⟨trim, angular, leaf table⟩ angles p false [full]

theorem Pricing.strict {Y : Config} {p : Forest} (d : Pricing Y p)
    (hy : admissible Y) (h : Closed p 1) : U < energy Y :=
  lt_of_not_ge fun hu =>
    reject (c := ⟨d.trim, d.angular, leaf d.table⟩) (g := d.grid) (x := chords Y)
      ⟨d.trim_ok, d.angular_ok,
        fun _ _ ht hc => hu.not_gt (leaf_sound d.allowed d.validTable hy hc ht)⟩
      h d.runs d.first

end
end T17.Grouped
#print axioms T17.Grouped.Pricing.strict

