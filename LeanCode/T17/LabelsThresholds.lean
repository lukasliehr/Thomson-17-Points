import T17.LabelsSound
import T17.LabelsRef

namespace T17.Labels
noncomputable section

def thresholdOK (i j : Vertex) : Bool :=
  let d := referenceDot i i * referenceDot j j
  let z := referenceDot i j * 10000
  decide (0 < d) && if i = j then true else
    if edge base i j then
      decide (0 < z) && decide (5657 ^ 2 * d < z ^ 2)
    else
      decide (z < 0) || decide (z ^ 2 < 3091 ^ 2 * d)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem thresholds_checked : allPairs thresholdOK = true := by decide +kernel

theorem product_pos (i j : Vertex) : 0 < referenceDot i i * referenceDot j j :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (allPairs_sound thresholds_checked i j)).1

theorem signed_lower (i j : Vertex) (hne : i ≠ j) (hA : edge base i j = true) :
    0 < referenceDot i j * 10000 ∧
    5657 ^ 2 * (referenceDot i i * referenceDot j j) < (referenceDot i j * 10000) ^ 2 := by
  simpa only [thresholdOK, hne, if_false, hA, if_true, Bool.and_eq_true_iff, decide_eq_true_eq]
    using (Bool.and_eq_true_iff.mp (allPairs_sound thresholds_checked i j)).2

theorem signed_upper (i j : Vertex) (hne : i ≠ j) (hA : edge base i j = false) :
    referenceDot i j * 10000 < 0 ∨
    (referenceDot i j * 10000) ^ 2 < 3091 ^ 2 * (referenceDot i i * referenceDot j j) := by
  simpa only [thresholdOK, hne, if_false, hA, Bool.false_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    using (Bool.and_eq_true_iff.mp (allPairs_sound thresholds_checked i j)).2

end
end T17.Labels

