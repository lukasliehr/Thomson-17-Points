import T17.HeightDefs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination

/-!
A convexity estimate for radical sums in §2. We correct each slope by the
two vanishing moments, then factor its derivative with w = √(1 − du).
This avoids differentiating the auxiliary function q.
-/
open Real
noncomputable section
namespace T17.RingSlope

def q₀ : ℝ := -2 * coul 0 ^ 5
def q₂ : ℝ := (15/4) * coul 0 ^ 5
def q (v : ℝ) : ℝ := (5*v - 2) * coul v ^ 5

def corrected (d u : ℝ) : ℝ :=
  d * (coul (d*u)^3 + q₀) / u - q₂ * d^3 * u

theorem coul_pos {t : ℝ} (ht : t < 1) : 0 < coul t :=
  inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))

theorem coul_sq {t : ℝ} (ht : t < 1) : (2-2*t) * coul t ^ 2 = 1 := by
  rw [coul, inv_pow, Real.sq_sqrt (by linarith : 0 ≤ 2-2*t)]
  exact mul_inv_cancel₀ (by linarith)

private theorem coul_mul_sqrt {t : ℝ} (ht : t < 1) :
    coul t * √(1 - t) = coul 0 := by
  rw [coul, coul, show 2-2*t = 2*(1-t) by ring, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  rw [mul_inv, mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (sub_pos.mpr ht)).ne', mul_one, mul_zero, sub_zero]

private theorem correction_factor {d u w c : ℝ} (hw : w^2 = 1 - d*u) :
    d * ((5*(d*u) - 2)*c^5 - -2*(c*w)^5 - (15/4)*(c*w)^5*(d*u)^2) =
    (d * (1-w)) * (1-w)^2 * c^5 *
      (12 + 36*w + 52*w^2 + 60*w^3 + 60*w^4 + 45*w^5 + 15*w^6) / 4 := by
  rw [show d*u = 1-w^2 by linarith]
  ring

private theorem factor_nonneg {d u w : ℝ} (hu : 0 < u) (hw : w^2 = 1 - d*u)
    (h0 : 0 ≤ w) : 0 ≤ d * (1 - w) := by
  apply nonneg_of_mul_nonneg_left _ (show 0 < 1 + w by positivity)
  exact le_of_le_of_eq (mul_nonneg (sq_nonneg d) hu.le) (by linear_combination d * hw)

private theorem correction_nonneg {d u : ℝ} (hu : 0 < u) (ht : d*u < 1) :
    0 ≤ d * (q (d*u) - q₀ - q₂ * (d*u)^2) := by
  let w := √(1-d*u)
  have hw : w^2 = 1 - d*u := Real.sq_sqrt (sub_nonneg.mpr ht.le)
  rw [q, q₀, q₂, ← coul_mul_sqrt ht, correction_factor hw]
  exact div_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (factor_nonneg hu hw (Real.sqrt_nonneg _)) (sq_nonneg _))
    (pow_nonneg (coul_pos ht).le _)) (by positivity)) (by norm_num)

private theorem corrected_hasDerivAt {d u : ℝ} (hu : 0 < u) (ht : d*u < 1) :
    HasDerivAt (corrected d) (d * (q (d*u) - q₀ - q₂ * (d*u)^2) / u^2) u := by
  have hh := (coul_hasDerivAt ht).comp u ((hasDerivAt_id' u).const_mul d)
  refine (((((hh.pow 3).add_const q₀).const_mul d).div (hasDerivAt_id' u) hu.ne').sub
    ((hasDerivAt_id' u).const_mul (q₂ * d^3))).congr_deriv ?_
  simp only [q, Function.comp_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, mul_one]
  field_simp
  linear_combination d * coul (d*u)^3 * coul_sq ht


theorem mul_lt {d u : ℝ} (hd : d ≤ 1) (hu : u ∈ Set.Ioo (0:ℝ) 1) : d*u < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_left hu.1.le hd) hu.2

theorem corrected_mono {d : ℝ} (hd : d ≤ 1) :
    MonotoneOn (corrected d) (Set.Ioo (0:ℝ) 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _) (fun u hu =>
    (corrected_hasDerivAt hu.1 (mul_lt hd hu)).continuousAt.continuousWithinAt)
    (fun u hu => (corrected_hasDerivAt (interior_subset hu).1
      (mul_lt hd (interior_subset hu))).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  rw [(corrected_hasDerivAt (interior_subset hx).1 (mul_lt hd (interior_subset hx))).deriv]
  exact div_nonneg (correction_nonneg (interior_subset hx).1
    (mul_lt hd (interior_subset hx))) (sq_nonneg _)


end T17.RingSlope
