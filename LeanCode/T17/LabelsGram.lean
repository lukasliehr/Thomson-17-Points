import T17.LabelsThresholds
import Mathlib.Tactic.NormNum

namespace T17.Labels
noncomputable section

theorem product_pos_real (i j : Vertex) :
    0 < (referenceDot i i : ℝ) * (referenceDot j j : ℝ) := by
  exact_mod_cast product_pos i j

private theorem lt_from_sq {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 < y ^ 2) : x < y :=
  (le_abs_self x).trans_lt ((sq_lt_sq.mp h).trans_eq (abs_of_nonneg hy))

theorem reference_lower (i j : Vertex) (hne : i ≠ j) (hA : edge base i j = true) :
    5657 / 10000 < referenceGram i j :=
  let d := (referenceDot i i : ℝ) * (referenceDot j j : ℝ)
  let z := (referenceDot i j : ℝ) * 10000
  have hd : 0 < d := product_pos_real i j
  have hz : 0 < (referenceDot i j : ℝ) * 10000 := by exact_mod_cast (signed_lower i j hne hA).1
  have hb : 5657 ^ 2 * ((referenceDot i i : ℝ) * (referenceDot j j : ℝ)) <
      ((referenceDot i j : ℝ) * 10000) ^ 2 := by exact_mod_cast (signed_lower i j hne hA).2
  have hsq : (5657 * Real.sqrt d) ^ 2 < z ^ 2 := by
    simpa only [z, d, mul_pow, Real.sq_sqrt (product_pos_real i j).le] using hb
  (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 10000) (Real.sqrt_pos_of_pos hd)).mpr
    (lt_from_sq hz.le hsq)

theorem reference_upper (i j : Vertex) (hne : i ≠ j) (hA : edge base i j = false) :
    referenceGram i j < 3091 / 10000 :=
  let d := (referenceDot i i : ℝ) * (referenceDot j j : ℝ)
  let z := (referenceDot i j : ℝ) * 10000
  have hd : 0 < d := product_pos_real i j
  have hp : 0 < 3091 * Real.sqrt d :=
    mul_pos (by norm_num) (Real.sqrt_pos_of_pos hd)
  (div_lt_div_iff₀ (Real.sqrt_pos_of_pos hd) (by norm_num : (0 : ℝ) < 10000)).mpr
    ((signed_upper i j hne hA).elim
      (fun h => lt_trans (by exact_mod_cast h : (referenceDot i j : ℝ) * 10000 < 0) hp)
      (fun h =>
        have hb : ((referenceDot i j : ℝ) * 10000) ^ 2 <
          3091 ^ 2 * ((referenceDot i i : ℝ) * (referenceDot j j : ℝ)) := by exact_mod_cast h
        have hsq : z ^ 2 < (3091 * Real.sqrt d) ^ 2 := by
          simpa only [z, d, mul_pow, Real.sq_sqrt (product_pos_real i j).le] using hb
        lt_from_sq hp.le hsq))

theorem reference_contacts (i j : Vertex) (hne : i ≠ j) :
    ((33 : ℝ) / 100 ≤ referenceGram i j ↔ edge base i j = true) :=
  ⟨fun h => Bool.eq_true_of_not_eq_false (fun hn =>
    (not_lt_of_ge h) ((reference_upper i j hne hn).trans (by norm_num))),
   fun h => le_of_lt (lt_trans (by norm_num) (reference_lower i j hne h))⟩

end
end T17.Labels

