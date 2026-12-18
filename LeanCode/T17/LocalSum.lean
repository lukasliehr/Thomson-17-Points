import T17.Stationary
import T17.LocalDefs
import Mathlib.Tactic.Linarith

/-! # The quadratic lower bound after summation

All sums here run over ordered pairs. The diagonal of the chord
comparison contributes a nonpositive square. Including it gives a
direct application of the Gram bound.
-/

namespace T17

noncomputable section
open Finset
open scoped RealInnerProductSpace

/-- The radial component of a chord is determined by its squared length. -/
theorem radial_eq {P Y : Config} (hP : admissible P) (hY : admissible Y) (i : Fin 17) :
    ⟪P i, (Y-P) i⟫ = -‖(Y-P) i‖^2 / 2 := by
  rw [Pi.sub_apply, inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real, hY.2,
    hP.2, real_inner_comm (P i) (Y i)]
  ring

theorem radial_sq {P Y : Config} (hP : admissible P) (hY : admissible Y) :
    (∑ i, ⟪P i, (Y-P) i⟫^2) ≤ (mass (Y-P))^2 / 4 :=
  let d := Y-P
  let hd : ∀ i, ⟪P i, d i⟫^2 = ⟪d i, d i⟫^2 / 4 :=
    fun i => by
      rw [show ⟪P i, d i⟫ = -‖d i‖^2 / 2 from radial_eq hP hY i, real_inner_self_eq_norm_sq]
      ring
  let diag : ∑ i, ⟪d i, d i⟫^2 ≤ ∑ i, ∑ j, ⟪d i, d j⟫^2 :=
    sum_le_sum fun i _ =>
      single_le_sum (f := fun j => ⟪d i, d j⟫^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  calc
    _ = (∑ i, ⟪d i, d i⟫^2) / 4 :=
      (sum_congr rfl fun i _ => hd i).trans (sum_div ..).symm
    _ ≤ _ := div_le_div_of_nonneg_right (diag.trans (gram_sq_le d)) (by norm_num)

/-- The linear terms after including the radial correction. -/
def chordCorrection (P d : Config) (i j : Fin 17) : ℝ :=
  (‖P i - P j‖⁻¹)^3 * (⟪P i, d j⟫ + ⟪P j, d i⟫ +
    ⟪P i, P j⟫ / 2 * (‖d i‖^2 + ‖d j‖^2))

private def work (P d : Config) (i j : Fin 17) : ℝ :=
  (‖P i - P j‖⁻¹)^3 * (⟪d i, P j⟫ - ⟪P i, P j⟫ * ⟪d i, P i⟫)

private theorem correction_eq {P d : Config} (h : ∀ i, ⟪P i, d i⟫ = -‖d i‖^2 / 2)
    (i j : Fin 17) : chordCorrection P d i j = work P d i j + work P d j i := by
  simp only [chordCorrection, work, norm_sub_rev (P j) (P i), real_inner_comm (P i) (P j),
    real_inner_comm (P i) (d j), real_inner_comm (P j) (d i),
    real_inner_comm (P i) (d i), real_inner_comm (P j) (d j), h]
  ring

/-- At a stationary configuration the linear work cancels the radial correction. -/
theorem stationary_displacement {P Y : Config} (hP : admissible P) (hY : admissible Y)
    (hst : stationary P) : ∑ i, ∑ j, chordCorrection P (Y-P) i j = 0 :=
  let w : ∑ i, ∑ j, work P (Y-P) i j = 0 :=
    sum_eq_zero fun i _ => stationary_projection hst i ((Y-P) i)
  let w' : ∑ i, ∑ j, work P (Y-P) j i = 0 := sum_comm.trans w
  by simp only [correction_eq (radial_eq hP hY), sum_add_distrib, w, w', add_zero]

private theorem chord_rearrange (P d : Config) (i j : Fin 17) :
    localTerm P d i j + chordCorrection P d i j =
      (‖P i - P j‖⁻¹)^3 * (⟪P i, d j⟫ + ⟪P j, d i⟫ + ⟪d i, d j⟫) +
      1.4765 * (‖P i - P j‖⁻¹)^5 * (⟪P i, d j⟫ + ⟪P j, d i⟫)^2 := by
  unfold localTerm chordCorrection
  ring

/-- Sum the one-pair bounds at a stationary configuration. -/
theorem local_sum {P Y : Config} (hP : admissible P) (hY : admissible Y) (hst : stationary P)
    (pair : let d := Y-P
            ∀ i j, i ≠ j →
              (‖P i - P j‖⁻¹)^3 * (⟪P i, d j⟫ + ⟪P j, d i⟫ + ⟪d i, d j⟫) +
              1.4765 * (‖P i - P j‖⁻¹)^5 * (⟪P i, d j⟫ + ⟪P j, d i⟫)^2 -
              1150 * ⟪d i, d j⟫^2 ≤ ‖Y i - Y j‖⁻¹ - ‖P i - P j‖⁻¹) :
    localQuad P (Y-P) - 575 * (mass (Y-P))^2 ≤ energy Y - energy P :=
  let d := Y-P
  let one : ∀ i j, (if i = j then 0 else localTerm P d i j) + chordCorrection P d i j -
      1150 * ⟪d i, d j⟫^2 ≤ ‖Y i - Y j‖⁻¹ - ‖P i - P j‖⁻¹ :=
    fun i j => if e : i = j then
      by simp [e, chordCorrection]
    else
      by simpa only [if_neg e, chord_rearrange] using pair i j e
  let total := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => one i j
  let q : (∑ i, ∑ j, if i = j then 0 else localTerm P d i j) = 2 * localQuad P d := by
    unfold localQuad
    ring
  let c : ∑ i, ∑ j, chordCorrection P d i j = 0 := stationary_displacement hP hY hst
  by
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← twice_energy, q, c] at total
    linarith only [total, gram_sq_le d]

end
end T17
