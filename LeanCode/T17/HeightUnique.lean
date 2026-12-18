import T17.HeightAdmissible
import T17.HeightEnergy
import T17.HeightSlope
import Mathlib.Analysis.Convex.Deriv

/-! Strict convexity of the energy as a function of the squared height. -/
open Real
noncomputable section
namespace T17
namespace RingSlope

def squareEnergy (z : ℝ) := ringEnergy z (√z) (√(1-z))

def pole (u : ℝ) := corrected 1 u + corrected (-1) u

def equator (u : ℝ) := 2*corrected (-c₁) u + 2*corrected (-c₂) u + corrected (-1) u

def aligned (c z : ℝ) := (1-c) * coul (c + (1-c)*z)^3

def opposite (c z : ℝ) := -(1+c) * coul (c - (1+c)*z)^3

def slope (z : ℝ) :=
  5*pole (√z) + 10*(aligned c₁ z + aligned c₂ z) +
  5*opposite 1 z + 10*(opposite c₁ z + opposite c₂ z) - 5*equator (√(1-z))

theorem pole_eq (u : ℝ) : pole u = (coul u ^ 3 - coul (-u)^3) / u := by
  simp only [pole, corrected, one_mul, neg_one_mul]
  ring

theorem D_first : 2*(-c₁) + 2*(-c₂) - 1 = 0 := by
  unfold c₁ c₂
  ring

theorem D_third : 2*(-c₁)^3 + 2*(-c₂)^3 - 1 = 0 := by
  unfold c₁ c₂
  linear_combination (3/16) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)

theorem equator_eq (u : ℝ) :
    equator u = (2*(-c₁)*coul (-c₁*u)^3 + 2*(-c₂)*coul (-c₂*u)^3 - coul (-u)^3) / u := by
  simp only [equator, corrected, neg_one_mul]
  linear_combination (q₀/u) * D_first - (q₂*u) * D_third

theorem sqrt_mem {u : ℝ} (hu : u ∈ Set.Ioo (0:ℝ) 1) : √u ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨Real.sqrt_pos.mpr hu.1, (Real.sqrt_lt_sqrt hu.1.le hu.2).trans_eq Real.sqrt_one⟩

theorem complement_mem {u : ℝ} (hu : u ∈ Set.Ioo (0:ℝ) 1) : 1-u ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨sub_pos.mpr hu.2, sub_lt_self _ hu.1⟩

theorem aligned_lt {z c : ℝ} (hc : c < 1) (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    c + (1-c)*z < 1 := by
  nlinarith [mul_pos (sub_pos.mpr hc) (sub_pos.mpr hz.2)]

theorem opposite_lt {z c : ℝ} (hc : -1 < c) (hc' : c ≤ 1)
    (hz : z ∈ Set.Ioo (0:ℝ) 1) : c - (1+c)*z < 1 :=
  lt_of_lt_of_le (sub_lt_self c (mul_pos (by linarith : 0 < 1+c) hz.1)) hc'

theorem coul_cube_lt {x y : ℝ} (hxy : x < y) (hy : y < 1) :
    coul x ^ 3 < coul y ^ 3 := by
  refine pow_lt_pow_left₀ ?_ (coul_pos (hxy.trans hy)).le (by decide)
  exact (inv_lt_inv₀ (Real.sqrt_pos.mpr (by linarith : 0 < 2-2*x))
    (Real.sqrt_pos.mpr (by linarith : 0 < 2-2*y))).mpr
    (Real.sqrt_lt_sqrt (by linarith) (by linarith))

theorem aligned_mono {c : ℝ} (hc : c < 1) :
    StrictMonoOn (aligned c) (Set.Ioo (0:ℝ) 1) := by
  intro x hx y hy hxy
  exact mul_lt_mul_of_pos_left
    (coul_cube_lt (add_lt_add_right (mul_lt_mul_of_pos_left hxy (sub_pos.mpr hc)) c)
      (aligned_lt hc hy)) (sub_pos.mpr hc)

theorem opposite_mono {c : ℝ} (hc : -1 < c) (hc' : c ≤ 1) :
    StrictMonoOn (opposite c) (Set.Ioo (0:ℝ) 1) := by
  intro x hx y hy hxy
  exact mul_lt_mul_of_neg_left
    (coul_cube_lt (sub_lt_sub_left (mul_lt_mul_of_pos_left hxy (by linarith : 0 < 1+c)) c)
      (opposite_lt hc hc' hx)) (by linarith : -(1+c) < 0)

theorem pole_mono : MonotoneOn pole (Set.Ioo (0:ℝ) 1) :=
  fun _ hx _ hy hxy => add_le_add (corrected_mono (le_refl 1) hx hy hxy)
    (corrected_mono (by norm_num : (-1:ℝ) ≤ 1) hx hy hxy)

theorem equator_mono : MonotoneOn equator (Set.Ioo (0:ℝ) 1) := by
  intro x hx y hy hxy
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (corrected_mono (by linarith [pent_cos_bounds.1] : -c₁ ≤ 1) hx hy hxy) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left
    (corrected_mono (by linarith [pent_cos_bounds.2.2.1] : -c₂ ≤ 1) hx hy hxy)
    (by norm_num : (0:ℝ) ≤ 2))) (corrected_mono (by norm_num : (-1:ℝ) ≤ 1) hx hy hxy)

theorem slope_mono : StrictMonoOn slope (Set.Ioo (0:ℝ) 1) := by
  intro x hx y hy hxy
  unfold slope
  linarith only [
    pole_mono (sqrt_mem hx) (sqrt_mem hy) (Real.sqrt_le_sqrt hxy.le),
    equator_mono (sqrt_mem (complement_mem hy)) (sqrt_mem (complement_mem hx))
      (Real.sqrt_le_sqrt (sub_lt_sub_left hxy 1).le),
    aligned_mono pent_cos_bounds.2.1 hx hy hxy,
    aligned_mono (by linarith [pent_cos_bounds.2.2.2] : c₂ < 1) hx hy hxy,
    opposite_mono (by norm_num : (-1:ℝ) < 1) (le_refl 1) hx hy hxy,
    opposite_mono (by linarith [pent_cos_bounds.1] : -1 < c₁) pent_cos_bounds.2.1.le hx hy hxy,
    opposite_mono pent_cos_bounds.2.2.1
      (by linarith [pent_cos_bounds.2.2.2] : c₂ ≤ 1) hx hy hxy]


theorem aligned_deriv {c z : ℝ} (hc : c < 1) (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => coul (c + (1-c)*x)) (aligned c z) z := by
  refine ((coul_hasDerivAt (aligned_lt hc hz)).comp z
    (((hasDerivAt_id' z).const_mul (1-c)).const_add c)).congr_deriv ?_
  rw [aligned, mul_one, mul_comm]

theorem opposite_deriv {c z : ℝ} (hc : -1 < c) (hc' : c ≤ 1)
    (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => coul (c - (1+c)*x)) (opposite c z) z := by
  refine ((coul_hasDerivAt (opposite_lt hc hc' hz)).comp z
    (((hasDerivAt_id' z).const_mul (1+c)).const_sub c)).congr_deriv ?_
  rw [opposite, mul_one, mul_comm]

theorem pole_deriv {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => 10 * (coul (√x) + coul (-√x))) (5*pole (√z)) z := by
  refine ((((coul_hasDerivAt (sqrt_mem hz).2).comp z (Real.hasDerivAt_sqrt hz.1.ne')).add
    ((coul_hasDerivAt (by linarith [(sqrt_mem hz).1] : -√z < 1)).comp z
      (Real.hasDerivAt_sqrt hz.1.ne').neg)).const_mul 10).congr_deriv ?_
  rw [pole_eq]
  ring

theorem tilt_deriv {d z : ℝ} (hd : d ≤ 1) (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => coul (d*√(1-x)))
      (coul (d*√(1-z))^3 * (d * (-1 / (2*√(1-z))))) z :=
  (coul_hasDerivAt (mul_lt hd (sqrt_mem (complement_mem hz)))).comp (h₂ := coul) z
    ((((hasDerivAt_id' z).const_sub 1).sqrt (complement_mem hz).1.ne').const_mul d)


theorem equator_deriv {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => 20*(coul (-c₁*√(1-x)) + coul (-c₂*√(1-x))) + 10*coul (-√(1-x)))
      (-(5*equator (√(1-z)))) z := by
  have hn := tilt_deriv (by norm_num : (-1:ℝ) ≤ 1) hz
  simp only [neg_one_mul] at hn
  refine ((((tilt_deriv (by linarith [pent_cos_bounds.1] : -c₁ ≤ 1) hz).add
    (tilt_deriv (by linarith [pent_cos_bounds.2.2.1] : -c₂ ≤ 1) hz)).const_mul 20).add
      (hn.const_mul 10)).congr_deriv ?_
  rw [equator_eq]
  ring

theorem axis_deriv {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => coul (1 - 2*x)) (opposite 1 z) z := by
  simpa only [one_add_one_eq_two] using opposite_deriv (by norm_num : (-1:ℝ) < 1) (le_refl 1) hz

theorem squareEnergy_deriv {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt squareEnergy (slope z) z := by
  have a := ((aligned_deriv pent_cos_bounds.2.1 hz).add
    (aligned_deriv (by linarith [pent_cos_bounds.2.2.2] : c₂ < 1) hz)).const_mul 10
  have b := ((opposite_deriv (by linarith [pent_cos_bounds.1] : -1 < c₁)
      pent_cos_bounds.2.1.le hz).add (opposite_deriv pent_cos_bounds.2.2.1
      (by linarith [pent_cos_bounds.2.2.2] : c₂ ≤ 1) hz)).const_mul 10
  change HasDerivAt (fun x => ringEnergy x (√x) (√(1-x))) (slope z) z
  simpa only [ringEnergy, slope, sub_eq_add_neg, add_assoc, Pi.add_apply] using
    ((((((pole_deriv hz).const_add (1/2 + 10*coul 0 + 5*(coul c₁ + coul c₂))).fun_add a).fun_add
      ((axis_deriv hz).const_mul 5)).fun_add b).fun_add (equator_deriv hz))

theorem squareEnergy_strictConvex :
    StrictConvexOn ℝ (Set.Ioo 0 1) squareEnergy :=
  StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo _ _)
    (fun _ hz => (squareEnergy_deriv hz).continuousAt.continuousWithinAt)
    ((slope_mono.congr (fun _ hz => (squareEnergy_deriv hz).deriv.symm)).mono interior_subset)

theorem sq_mem {h : ℝ} (hh : h ∈ Set.Ioo (0:ℝ) 1) : h^2 ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨pow_pos hh.1 _, by nlinarith [hh.1,hh.2]⟩

theorem F_eq_square {h : ℝ} (hh : h ∈ Set.Ioo (0:ℝ) 1) : F h = squareEnergy (h^2) := by
  rw [F_eq_ringEnergy hh, squareEnergy, Real.sqrt_sq hh.1.le]

theorem F_deriv {h : ℝ} (hh : h ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt F (slope (h^2) * (2*h)) h := by
  have hs := (squareEnergy_deriv (sq_mem hh)).comp (h := fun x : ℝ => x^2) h ((hasDerivAt_id' h).fun_pow 2)
  norm_num at hs
  exact hs.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hh.1 hh.2)
    fun x hx => F_eq_square hx)

theorem critical_slope {h : ℝ} (hh : critical h) : slope (h^2) = 0 :=
  (mul_eq_zero.mp ((F_deriv hh.1).unique hh.2)).resolve_right
    (mul_ne_zero two_ne_zero hh.1.1.ne')

end RingSlope
open RingSlope

/-- Uniqueness of the critical height in the full open physical interval. -/
theorem critical_unique {h k : ℝ} (hh : critical h) (hk : critical k) : k = h :=
  (sq_eq_sq₀ hk.1.1.le hh.1.1.le).mp
    (slope_mono.injOn (sq_mem hk.1) (sq_mem hh.1)
      ((critical_slope hk).trans (critical_slope hh).symm))

end T17
