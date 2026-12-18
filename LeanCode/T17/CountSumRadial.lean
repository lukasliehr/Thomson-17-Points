import T17.CountSumData
import Mathlib.Data.List.OfFn

/-! Exact radial and derivative estimates for a tagged side. -/
noncomputable section
namespace T17.Counts
open Rank T17.Inner Curves

theorem sum_mapD {α : Type} (l : List α) (z : α) (f : α → ℕ) :
    (l.map f).sum = ∑ i : Fin l.length, f (l.getD i.val z) := by
  simp (disch := exact Fin.isLt _) only [← List.sum_ofFn,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,
    Option.getD_some,List.ofFn_getElem_eq_map]

theorem series_bound (cs : List ℤ) {t : ℝ} (ht : |t| ≤ 1) :
    |seriesR cs t| ≤ ((cs.map Int.natAbs).sum : ℕ) :=
  have hb (i : Fin cs.length) : |((cs.getD i.val 0 : ℤ) : ℝ) * CAP.Wsos.tV t i.val| ≤
      ((cs.getD i.val 0).natAbs : ℝ) :=
    (abs_mul _ _).le.trans
      ((mul_le_mul_of_nonneg_left (CAP.Wsos.abs_tV_le ht _) (abs_nonneg _)).trans
        (by simp))
  have h : |seriesR cs t| ≤ ∑ i : Fin cs.length, ((cs.getD i.val 0).natAbs : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hb i)
  by simpa only [sum_mapD cs 0 Int.natAbs, Nat.cast_sum] using h

def lower (e : Bool) : ℕ := if e then 1330 else 0
def upper (e : Bool) : ℕ := if e then 1734 else 1330

structure Calibrated (e : Bool) (c : Curve) : Prop where
  left : c.lo = lower e
  right : c.hi = upper e

theorem Calibrated.covers {c : Curve} {x : Side}
    (h : Calibrated x.e c) (hx : x.allowed) : Covers c.lo c.hi x.t := by
  rw [h.left,h.right]
  cases he : x.e <;> norm_num [Side.allowed,he,Covers,lower,upper] at hx ⊢
  all_goals exact hx

theorem Calibrated.unit {c : Curve} {x : Side}
    (h : Calibrated x.e c) (hx : x.allowed) : |c.arg x.t| ≤ 1 := by
  rw [Curve.arg,h.left,h.right]
  cases he : x.e <;> norm_num [Side.allowed,he,lower,upper,abs_le] at hx ⊢
  all_goals constructor <;> linarith only [hx.1,hx.2]

namespace Data

variable {D : Data}

structure Prepared (D : Data) : Prop where
  count : D.Z.length = 18
  rad : ∀ e, Calibrated e (D.rad e) ∧ ∃ a, (D.rad e).verifiedRadial a = true
  inv : ∀ e, Calibrated e (D.inv e) ∧ ∃ a b, (D.inv e).verifiedInv a b = true

theorem Prepared.mass (h : D.Prepared) :
    Zonal.mass D.z = ((D.Z.map fun u => u^2).sum : ℕ) / (2^49 : ℝ)^2 := by
  rw [sum_mapD D.Z 0 (fun u => u^2),Nat.cast_sum,Finset.sum_div]
  simp only [Zonal.mass,z,div_pow,Nat.cast_pow]
  rw [← h.count]


theorem Prepared.coeff (h : D.Prepared) {x : Side} (hx : x.allowed) :
    |(D.rad x.e).linear x.t| ≤ D.bound x.e := by
  simpa only [Curve.linear,abs_div,abs_of_pos (show 0 < (2:ℝ)^((D.rad x.e).prec+1) by positivity),
    bound] using div_le_div_of_nonneg_right
      (series_bound (D.rad x.e).force ((h.rad x.e).1.unit hx))
      (show 0 ≤ (2:ℝ)^((D.rad x.e).prec+1) by positivity)

theorem Prepared.approx (h : D.Prepared) {x : Side} (hx : x.allowed) :
    (D.rad x.e).approx x.t - (D.rad x.e).loss ≤
      (1+(1+x.t)*(D.rad x.e).linear x.t) * (Real.sqrt (2-2*x.t))⁻¹ :=
  let ⟨cal,_,ok⟩ := h.rad x.e
  Curve.radial_sound ok (cal.covers hx)

theorem Prepared.deriv (h : D.Prepared) {x : Side} (hx : x.allowed) :
    |(D.inv x.e).approx x.t - (Real.sqrt (2-2*x.t))⁻¹^3| ≤ (D.inv x.e).loss :=
  let ⟨cal,_,_,ok⟩ := h.inv x.e
  Curve.inverse_sound ok (cal.covers hx)

end Data
end T17.Counts
