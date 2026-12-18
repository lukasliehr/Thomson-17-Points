import T17.LocalDefs
import Mathlib.Tactic.FieldSimp

/-! Exact estimates for the inverse chord in the local comparison (Section 3). -/
noncomputable section
namespace T17.Local
open scoped RealInnerProductSpace

private theorem coefficient {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hy : v ≤ 1.0076 * u) :
    0 ≤ 2 * u^2 * (v + 2 * u) - 1.481 * v * (u + v)^2 :=
  have hb : (u + v)^2 ≤ (2.0076 * u)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hp := mul_le_mul_of_nonneg_left hb hv.le
  have hm := mul_le_mul_of_nonneg_left hy (sq_nonneg u)
  by linarith only [hp, hm, show 0 < u^3 by positivity]

private theorem chord_identity {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    4*u^5*v * (v⁻¹ - u⁻¹ - (u⁻¹)^3*((u^2-v^2)/2) -
        1.481*(u⁻¹)^5*((u^2-v^2)/2)^2) =
      (v-u)^2 * (2*u^2*(v+2*u) - 1.481*v*(u+v)^2) := by
  field_simp
  ring

private theorem mixed (l q : ℝ) :
    1.4765 * l^2 - 500*q^2 ≤ 1.481*(l+q)^2 := by
  nlinarith only [sq_nonneg (0.003*l + q), sq_nonneg l, sq_nonneg q]

theorem chord {u v l q : ℝ} (hu : 0 < u) (hv : 0 < v) (hl : 0.716 ≤ u^2)
    (hf : (u⁻¹)^5 ≤ 2.3) (hs : l+q = (u^2-v^2)/2) (ha : (l+q)^2 ≤ 2*0.0038^2) :
    (u⁻¹)^3*(l+q) + 1.4765*(u⁻¹)^5*l^2 - 1150*q^2 ≤ v⁻¹-u⁻¹ :=
  have hn : -0.0054 ≤ l+q := by nlinarith only [ha, sq_nonneg (l+q+0.0054)]
  have hy : v ≤ 1.0076*u := by nlinarith only [hn, hs, hl, hu, hv]
  have hb := mul_nonneg (sq_nonneg (v-u)) (coefficient hu hv hy)
  have hc := nonneg_of_mul_nonneg_right (hb.trans_eq (chord_identity hu hv).symm)
    (show 0 < 4*u^5*v by positivity)
  have hd := mul_le_mul_of_nonneg_left (mixed l q) (show 0 ≤ (u⁻¹)^5 by positivity)
  have he := mul_le_mul_of_nonneg_right hf (sq_nonneg q)
  by
    rw [← hs] at hc
    linarith only [hc, hd, he]

end T17.Local

