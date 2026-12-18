import T17.FactorCert
import T17.Height

/-! Identify the exact radical coordinates of the checker with the
trigonometric definition used in the theorem statement. -/

noncomputable section
namespace T17.Factor
open Real
open scoped RealInnerProductSpace

private theorem cos_val (h : ℝ) {k : ℕ} (hk : k < 10) :
    (cosK k).val h = Real.cos ((k:ℝ) * π / 5) := (show (cosK k).val h = pcos k by
  interval_cases k <;> norm_num [cosK, pcos, c₁, c₂] <;> ring).trans (pcos_eq hk)

private theorem sin_val (h : ℝ) {k : ℕ} (hk : k < 10) :
    (sinK k).val h = Real.sin ((k:ℝ) * π / 5) := by
  by_cases he : k = 0 ∨ k = 5
  · rcases he with rfl | rfl <;> norm_num [sinK]
  · simp only [sinK, Bool.or_eq_true, beq_iff_eq, if_neg he, apply_ite (fun x : Expr => x.val h),
      val_sub, val_const, val_root, val_mul, cos_val h hk, Nat.cast_one, Nat.cast_zero,
      ← sq, ← Real.sin_sq, Real.sqrt_sq_eq_abs]
    split
    · rename_i hm
      exact abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [Real.pi_pos, show (k:ℝ) < 5 by exact_mod_cast hm]))
    · rename_i hm
      have hs : Real.sin ((k:ℝ) * π / 5) ≤ 0 := by
        rw [← Real.sin_sub_two_pi]
        exact sin_nonpos_of_nonpos_of_neg_pi_le
          (by nlinarith [Real.pi_pos, show (k:ℝ) < 10 by exact_mod_cast hk])
          (by nlinarith [Real.pi_pos, show (5:ℝ) ≤ k by exact_mod_cast Nat.le_of_not_gt hm])
      rw [abs_of_nonpos hs, zero_sub, neg_neg]

theorem coord_val (h : ℝ) (i : Fin 17) (a : Fin 3) :
    (coord i a).val h = X h i a := by
  have hk : angleK i < 10 := by
    unfold angleK
    split_ifs <;> omega
  rw [X_eq_angle h i, ← cos_val h hk, ← sin_val h hk]
  fin_cases a <;> simp [coord, ringCoord, heightR, heightZ, angleK, sq] <;>
    split_ifs <;> first | omega | simp

theorem inner_val (h : ℝ) (i j : Fin 17) :
    (innerE i j).val h = ⟪X h i, X h j⟫ := by
  simp [innerE, total_val, coord_val, PiLp.inner_apply, mul_comm]

theorem in_unit {h : ℝ} (hh : Within h) : h ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨by linarith [hh.1], by linarith [hh.2]⟩

theorem chord_val {h : ℝ} (hh : Within h) (i j : Fin 17) :
    (sqChord i j).val h = ‖X h i - X h j‖ ^ 2 := by
  rw [norm_sub_sq_real, X_norm (in_unit hh), X_norm (in_unit hh)]
  simp [sqChord, inner_val]
  ring

theorem cube_val {h : ℝ} (hh : Within h) (i j : Fin 17) :
    (cubeInv i j).val h = (‖X h i - X h j‖⁻¹)^3 := by
  simp only [cubeInv, val_mul, val_inv, val_root, chord_val hh, Real.sqrt_sq (norm_nonneg _),
    ← inv_pow]
  ring

theorem fifth_val {h : ℝ} (hh : Within h) (i j : Fin 17) :
    (fifthInv i j).val h = (‖X h i - X h j‖⁻¹)^5 := by
  simp only [fifthInv, val_mul, cube_val hh, val_inv, chord_val hh, ← inv_pow]
  ring

theorem pair_bound {h : ℝ} (hh : Within h) (i j : Fin 17) (hij : i ≠ j) :
    0.716 ≤ ‖X h i - X h j‖^2 ∧ (‖X h i - X h j‖⁻¹)^5 ≤ 2.3 := by
  have hp := (CAP.Enum.allBelow_iff _ 17).mp
    ((CAP.Enum.allBelow_iff _ 17).mp pair_cert i i.isLt) j j.isLt
  simp only [pairCheck, Bool.or_eq_true, beq_iff_eq, Fin.val_inj, hij,
    false_or, Bool.and_eq_true] at hp
  have e := And.intro (positive_sound hp.1 hh) (positive_sound hp.2 hh)
  simp only [val_sub, val_mul, val_const, Nat.cast_ofNat, chord_val hh, fifth_val hh] at e
  constructor <;> linarith [e.1, e.2]

end T17.Factor

