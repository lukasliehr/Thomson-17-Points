import T17.Chord

/-! Entrywise motions of the Gram matrix in terms of aligned mass. -/
noncomputable section
namespace T17.Local
open scoped RealInnerProductSpace
open Finset

theorem two_le_mass (d : Config) {i j : Fin 17} (hij : i ≠ j) :
    ‖d i‖^2 + ‖d j‖^2 ≤ mass d :=
  calc
    _ = ∑ k ∈ ({i,j} : Finset (Fin 17)), ‖d k‖^2 := (sum_pair hij).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

theorem gram_shift (P Y : Config) (i j : Fin 17) :
    gram Y i j - gram P i j = ⟪(Y-P) i,Y j⟫ + ⟪P i,(Y-P) j⟫ := by
  simp [gram, inner_sub_left, inner_sub_right]

theorem gram_change {P Y : Config} (hP : admissible P) (hY : admissible Y)
    {i j : Fin 17} (hij : i ≠ j) :
    (gram Y i j - gram P i j)^2 ≤ 2 * mass (Y-P) :=
  let d := Y-P
  have e : gram Y i j - gram P i j = ⟪d i,Y j⟫ + ⟪P i,d j⟫ := gram_shift P Y i j
  have a : ⟪d i,Y j⟫^2 ≤ ‖d i‖^2 := by simpa [hY.2] using inner_sq_le (d i) (Y j)
  have b : ⟪P i,d j⟫^2 ≤ ‖d j‖^2 := by simpa [hP.2] using inner_sq_le (P i) (d j)
  calc
    _ = (⟪d i,Y j⟫ + ⟪P i,d j⟫)^2 := congrArg (· ^ 2) e
    _ ≤ 2 * mass d := by linarith only [a, b, sq_nonneg (⟪d i,Y j⟫ - ⟪P i,d j⟫), two_le_mass d hij]

theorem change_exact (P Y : Config) (i j : Fin 17) :
    ⟪P i,(Y-P) j⟫ + ⟪P j,(Y-P) i⟫ + ⟪(Y-P) i,(Y-P) j⟫ =
      gram Y i j - gram P i j := by
  simp only [Pi.sub_apply, inner_sub_left, inner_sub_right, gram, real_inner_comm (Y i) (P j),
    real_inner_comm (P i) (P j)]
  ring

theorem norm_sq {P : Config} (hP : admissible P) (i j : Fin 17) :
    ‖P i-P j‖^2 = 1 - 2 * gram P i j + 1 := by
  simpa only [hP.2, gram, one_pow] using norm_sub_sq_real (P i) (P j)

theorem pair_bound {P Y : Config} (hP : admissible P) (hY : admissible Y)
    (hb : LocalBounds P) (hm : mass (Y-P) ≤ 0.0038^2) (i j : Fin 17) (hij : i ≠ j) :
    let d := Y-P
    (‖P i-P j‖⁻¹)^3 * (⟪P i,d j⟫ + ⟪P j,d i⟫ + ⟪d i,d j⟫) +
      1.4765 * (‖P i-P j‖⁻¹)^5 * (⟪P i,d j⟫ + ⟪P j,d i⟫)^2 - 1150 * ⟪d i,d j⟫^2 ≤
        ‖Y i-Y j‖⁻¹ - ‖P i-P j‖⁻¹ :=
  chord (norm_pos_iff.mpr (sub_ne_zero.mpr (hP.1.ne hij)))
    (norm_pos_iff.mpr (sub_ne_zero.mpr (hY.1.ne hij)))
    (hb.pairs i j hij).1 (hb.pairs i j hij).2
    ((change_exact P Y i j).trans (by linarith only [norm_sq hP i j, norm_sq hY i j]))
    ((congrArg (· ^ 2) (change_exact P Y i j)).trans_le
      ((gram_change hP hY hij).trans (by linarith only [hm])))

end T17.Local

