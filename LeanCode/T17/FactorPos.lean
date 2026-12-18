import T17.FactorCert

/-! Turn the positive row margins from the interval checker into positivity
of each real matrix, then add the packed Gram witness back in. -/

noncomputable section
namespace T17.Factor

open CAP.Enum Matrix

def mat (n : ℕ) (x : ℕ → ℕ → Expr) (h : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (x i j).val h

theorem mat_pos {n : ℕ} (x : ℕ → ℕ → Expr) {h : ℝ} (hh : Within h)
    (sym : ∀ i j, mat n x h i j = mat n x h j i)
    (test : allBelow (fun i => positive (margin n x i)) n = true) :
    (mat n x h).PosDef := CAP.PSD.posDef_of_dominant _ sym fun i => by
  have hm := positive_sound ((allBelow_iff _ n).mp test i i.isLt) hh
  simpa only [margin, val_sub, sub_pos, total_val, beq_iff_eq, Fin.val_inj,
    apply_ite (fun z : Expr => z.val h), val_const, Nat.cast_zero, val_mag, mat] using hm

theorem data_val (r s : ℕ) (h : ℝ) :
    (data r s).val h = (CAP.PSD.dataEntry par rows r s : ℝ) := by
  simp only [data, val_sub, val_const, CAP.PSD.dataEntry, Int.cast_sub, Int.cast_natCast,
    Int.cast_pow, Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]

theorem gramE_val (r s : Fin 51) (h : ℝ) : (gramE r s).val h = G r s := by
  change _ = ((CAP.PSD.gram par rows r s : ℤ) : ℝ)
  simp only [gramE, CAP.PSD.gram, beq_iff_eq, Fin.val_inj,
    apply_ite (fun x : Expr => x.val h), apply_ite (Int.cast : ℤ → ℝ), val_mul,
    val_const, Nat.cast_ofNat, data_val, Int.cast_mul, Int.cast_ofNat]
  rfl

theorem localMatrix_sym (h : ℝ) (i j : Fin 51) : localMatrix h i j = localMatrix h j i := by
  rcases lt_trichotomy i.val j.val with l | e | g
  · simp only [localMatrix, symEntry, if_pos l, if_neg l.asymm]
  · simp only [localMatrix, e]
  · simp only [localMatrix, symEntry, if_pos g, if_neg g.asymm]

theorem residual_mat (h : ℝ) :
    mat 51 residual h = (10:ℝ)^12 • localMatrix h - G := by
  ext i j
  simp only [mat, residual, val_sub, val_mul, val_const, Nat.cast_pow, Nat.cast_ofNat,
    gramE_val, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, localMatrix]

theorem residual_sym (h : ℝ) (i j : Fin 51) :
    mat 51 residual h i j = mat 51 residual h j i := by
  rw [residual_mat, Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
    localMatrix_sym h i j]
  exact congrArg (_ - ·) (congrArg (Int.cast : ℤ → ℝ) (CAP.PSD.gram_symm par rows i j))

theorem residual_pos {h : ℝ} (hh : Within h) : (mat 51 residual h).PosDef :=
  mat_pos residual hh (residual_sym h) matrix_cert

theorem matrix_pos {h : ℝ} (hh : Within h) : (localMatrix h).PosDef := by
  have hp := (residual_pos hh).add_posSemidef G_pos.posSemidef
  rw [residual_mat, sub_add_cancel] at hp
  simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : (10:ℝ)^12 ≠ 0), one_smul] using
    hp.smul (by norm_num : (0:ℝ) < ((10:ℝ)^12)⁻¹)

end T17.Factor

