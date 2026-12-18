import T17.RankQuery
import T17.RankBlock

/-! Rank test with neighborhood masks and biased search. -/
noncomputable section
namespace T17.Rank.Fast
open CAP.Enum Matrix
open scoped Matrix

def test (r : Packed) : Bool :=
  usable r.B && (usable r.Z && (usable r.Y && (symmetry (raw r.Z) &&
  (decide (0 < r.h) && (decide (0 ≤ r.threshold) && (r.matchesRows &&
  (rowCheck (product r.B r.B - r.h • (1 : Raw)) &&
  (rowCheck (r.h • diagonal r.witness.z - product r.Y r.B) &&
    decide (0 < net r)))))))))

theorem test_checker (r : Packed) : test r = r.check := by
  rw [test, net_eq]
  rfl

theorem discard_mask {r : List Packed} (h : allList test r = true) :
    Discards (r.map Packed.graph) :=
  discard ((congrArg (fun f => allList f r) (funext test_checker)) ▸ h)

end T17.Rank.Fast

