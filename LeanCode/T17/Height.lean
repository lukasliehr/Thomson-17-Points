import T17.Basic
import T17.HeightDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.SplitIfs

/-! The ten angles used by the pentagons and their scalar products. -/
open scoped BigOperators Classical RealInnerProductSpace
open Real
noncomputable section
namespace T17

private theorem cos2 : Real.cos (2 * (π / 5)) = c₁ := by
  rw [cos_two_mul, cos_pi_div_five, c₁]
  linear_combination (1/8) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)

private theorem cos1 : Real.cos (π / 5) = -c₂ :=
  cos_pi_div_five.trans (by unfold c₂; ring)

theorem X_eq_angle (h : ℝ) (i : Fin 17) :
    X h i = !₂[heightR h i * Real.cos ((angleK i : ℝ) * π / 5),
      heightR h i * Real.sin ((angleK i : ℝ) * π / 5), heightZ h i] := by
  unfold X ring heightR heightZ angleK
  split_ifs <;> first | omega | simp <;> ring_nf <;> simp

private theorem angleK_lt (i : Fin 17) : angleK i < 10 := by
  unfold angleK
  split_ifs <;> omega


theorem pcos_eq {k : ℕ} (hk : k < 10) : pcos k = Real.cos ((k:ℝ) * π / 5) := by
  interval_cases k <;> norm_num [pcos]
  · exact cos1.symm.trans cos_pi_div_five
  · rw [show 2 * π / 5 = 2 * (π / 5) by ring, cos2]
  · rw [show 3 * π / 5 = π - 2 * (π / 5) by ring, cos_pi_sub, cos2]
  · rw [show 4 * π / 5 = π - π / 5 by ring, cos_pi_sub, cos1, neg_neg]
  · rw [show 6 * π / 5 = π / 5 + π by ring, cos_add_pi, cos1, neg_neg]
  · rw [show 7 * π / 5 = 2 * (π / 5) + π by ring, cos_add_pi, cos2]
  · rw [show 8 * π / 5 = 2 * π - 2 * (π / 5) by ring, cos_two_pi_sub, cos2]
  · rw [show 9 * π / 5 = 2 * π - π / 5 by ring, cos_two_pi_sub, cos1]

private theorem cos_diff_eq (i j : Fin 17) :
    Real.cos ((angleK i:ℝ) * π / 5 - (angleK j:ℝ) * π / 5) =
      pcos ((angleK i + 10 - angleK j) % 10) := by
  rw [pcos_eq (Nat.mod_lt _ (by decide)), ← Real.cos_add_two_pi,
    ← Real.cos_add_nat_mul_two_pi ((↑((angleK i + 10 - angleK j) % 10) : ℝ) * π / 5)
        ((angleK i + 10 - angleK j) / 10)]
  have e := congrArg (Nat.cast (R := ℝ)) (Nat.mod_add_div (angleK i + 10 - angleK j) 10)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (show angleK j ≤ angleK i + 10 from
    Nat.le_trans (angleK_lt j).le (Nat.le_add_left 10 _)), Nat.cast_ofNat] at e
  exact congrArg Real.cos (by linear_combination -(π/5) * e)

private theorem XX (h : ℝ) (i j : Fin 17) :
    ⟪X h i, X h j⟫ = heightZ h i * heightZ h j + heightR h i * heightR h j *
        Real.cos ((angleK i:ℝ) * π / 5 - (angleK j:ℝ) * π / 5) := by
  simp [X_eq_angle, PiLp.inner_apply, Fin.sum_univ_three, Real.cos_sub]
  ring

private theorem heightZR {h : ℝ} (hh : h ∈ Set.Ioo (0:ℝ) 1) (i : Fin 17) :
    heightZ h i ^ 2 + heightR h i ^ 2 = 1 := by
  have h1 : 0 ≤ 1 - h^2 := by nlinarith [hh.1,hh.2]
  unfold heightZ heightR
  split_ifs <;> first | omega | simp [Real.sq_sqrt h1]

theorem inner_X {h : ℝ} (_hh : h ∈ Set.Ioo (0:ℝ) 1) (i j : Fin 17) :
    ⟪X h i, X h j⟫ = heightZ h i * heightZ h j + heightR h i * heightR h j *
        pcos ((angleK i + 10 - angleK j) % 10) := by
  rw [XX, cos_diff_eq]

theorem X_norm {h : ℝ} (hh : h ∈ Set.Ioo (0:ℝ) 1) (i : Fin 17) :
    ‖X h i‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq,
    XX, sub_self, cos_zero, mul_one, ← sq, ← sq, one_pow, heightZR hh]
end T17
