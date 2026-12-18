import T17.Height

/-! Distinctness of all seventeen sites in the open interval. -/
open scoped RealInnerProductSpace
open Real
noncomputable section
namespace T17

theorem pent_cos_bounds : 0 < c₁ ∧ c₁ < 1 ∧ -1 < c₂ ∧ c₂ < 0 := by
  unfold c₁ c₂
  constructor <;> repeat' first | constructor | nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_nonneg 5]

private theorem pcos_lt {k : ℕ} (hl : 0 < k) (hu : k < 10) : pcos k < 1 := by
  interval_cases k <;> simp [pcos] <;> linarith [pent_cos_bounds.1, pent_cos_bounds.2.1, pent_cos_bounds.2.2.1, pent_cos_bounds.2.2.2]

private theorem angle_separates {h : ℝ} (hh : h ∈ Set.Ioo (0 : ℝ) 1)
    {i j : Fin 17} (hij : i ≠ j) (hz : heightZ h i = heightZ h j) :
    2 ≤ i.val ∧ heightR h i = heightR h j ∧ 0 < (angleK i + 10 - angleK j) % 10 := by
  unfold heightZ at hz
  split_ifs at hz <;> first | linarith [hh.1,hh.2] | omega | (unfold heightR angleK; split_ifs <;> first | omega | exact ⟨by omega, rfl, by omega⟩)

private theorem outer_radius_pos {h : ℝ} (hh : h ∈ Set.Ioo (0:ℝ) 1)
    {i : Fin 17} (hi : 2 ≤ i.val) : 0 < heightR h i := by
  simp [heightR, not_lt.mpr hi]
  split <;> first | exact Real.sqrt_pos.mpr (by nlinarith [hh.1,hh.2]) | exact zero_lt_one

theorem X_admissible {h : ℝ} (hh : h ∈ Set.Ioo (0:ℝ) 1) : admissible (X h) := by
  refine ⟨fun i j hij => ?_, X_norm hh⟩
  have hz : heightZ h i = heightZ h j := by
    simpa [X_eq_angle] using congrArg (fun x : V => x 2) hij
  by_contra hne
  obtain ⟨hi, hr, hk⟩ := angle_separates hh hne hz
  have he := inner_X hh i j
  rw [← hij, ← hz, ← hr, inner_X hh i i, Nat.add_sub_cancel_left, show pcos (10 % 10) = 1 by rfl, mul_one, add_right_inj] at he
  exact (mul_lt_of_lt_one_right (mul_pos (outer_radius_pos hh hi) (outer_radius_pos hh hi))
    (pcos_lt hk (Nat.mod_lt _ (by decide)))).ne he.symm
end T17
