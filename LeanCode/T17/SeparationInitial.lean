import T17.SeparationKernel
import T17.SeparationMinorant

/-! The initial Legendre minorant proves a bound without using stationarity. -/
open scoped RealInnerProductSpace
open Finset
noncomputable section
namespace T17.Separation

def gain : ℝ := 1226933405801 / 10000000000000
def mean : ℝ := 8599895636748 / 10000000000000

variable {Y : Config}

theorem gram_chord (hy : admissible Y) (i j : Fin 17) :
    gram Y i j = 1 - ‖Y i - Y j‖^2 / 2 := by
  rw [gram, norm_sub_sq_real, hy.2, hy.2]
  ring

theorem pair_base (hy : admissible Y) {i j : Fin 17} (hij : i ≠ j) :
    initialH (gram Y i j) ≤ ‖Y i - Y j‖⁻¹ := by
  have h := Base.proven (x := ‖Y i - Y j‖ / 2) (by positivity)
    (by linarith [norm_sub_le (Y i) (Y j), hy.2 i, hy.2 j])
  rw [show 2*(‖Y i - Y j‖/2) = ‖Y i - Y j‖ by ring, add_zero, ← gram_chord hy, mul_comm] at h
  simpa only [one_div, gain] using
    (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (hy.1.ne hij)))).mpr h

theorem pair_near (hy : admissible Y) {i j : Fin 17} (hij : i ≠ j)
    (hij' : 0.82 ≤ gram Y i j) :
    initialH (gram Y i j) + gain ≤ ‖Y i - Y j‖⁻¹ := by
  have h := Near.proven (x := 5*‖Y i - Y j‖ / 3) (by positivity)
    (by nlinarith [gram_chord hy i j])
  rw [show 3/5*(5*‖Y i - Y j‖/3) = ‖Y i - Y j‖ by ring, ← gram_chord hy, mul_comm] at h
  simpa only [one_div, gain] using
    (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (hy.1.ne hij)))).mpr h

def leftover (Y : Config) (i j : Fin 17) : ℝ :=
  ‖Y i - Y j‖⁻¹ - initialH (gram Y i j) + if i = j then initialH 1 else 0

theorem leftover_nonneg (hy : admissible Y) (i j : Fin 17) : 0 ≤ leftover Y i j := by
  by_cases h : i = j
  · simp [leftover, h, gram, hy.2]
  · simpa [leftover, h] using sub_nonneg.mpr (pair_base hy h)

theorem leftover_total (hy : admissible Y) {i j : Fin 17} (hij : i ≠ j)
    (hij' : 0.82 ≤ gram Y i j) :
    2*gain ≤ ∑ k, ∑ l, leftover Y k l := by
  have row (a b : Fin 17) (hne : a ≠ b) (hg : 0.82 ≤ gram Y a b) :
      gain ≤ ∑ l, leftover Y a l :=
    le_trans (by simpa [leftover, hne] using (le_sub_iff_add_le'.mpr (pair_near hy hne hg)))
      (single_le_sum (f := leftover Y a) (fun l _ => leftover_nonneg hy a l) (mem_univ b))
  calc
    _ = gain + gain := two_mul _
    _ ≤ (∑ l, leftover Y i l) + ∑ l, leftover Y j l :=
      add_le_add (row i j hij hij')
        (row j i hij.symm (hij'.trans_eq (real_inner_comm (Y j) (Y i))))
    _ = ∑ k ∈ ({i,j} : Finset (Fin 17)), ∑ l, leftover Y k l := (sum_pair (f := fun k => ∑ l, leftover Y k l) hij).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun k _ _ => sum_nonneg fun l _ => leftover_nonneg hy k l)

theorem leftover_sum (Y : Config) : (∑ k, ∑ l, leftover Y k l) =
    2*energy Y - (∑ k, ∑ l, initialH (gram Y k l)) + 17*initialH 1 := by
  simp [leftover, sum_add_distrib, sum_sub_distrib, ← twice_energy]

theorem minorant_lower {Y : Config}
    (hk : PosKernel (fun i j => initialH (gram Y i j) - mean)) :
    289*mean ≤ ∑ k, ∑ l, initialH (gram Y k l) := by
  have h := hk (fun _ => 1)
  simp [sum_sub_distrib] at h
  linarith only [h]


theorem exclusion_margin :
    2*106.05040484 - 289*mean + 17*initialH 1 < 2*gain := by
  norm_num [initialH, mean, gain]

theorem initial_bound (hy : admissible Y)
    (hk : PosKernel (fun i j => initialH (gram Y i j) - mean))
    (hu : energy Y ≤ 106.05040484) (i j : Fin 17) (hij : i ≠ j) : gram Y i j < 0.82 :=
  lt_of_not_ge fun he => by
    linarith only [hu, exclusion_margin, leftover_total hy hij he, leftover_sum Y, minorant_lower hk]

end T17.Separation

