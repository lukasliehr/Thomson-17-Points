import T17.LabelsCommon
import Mathlib.Tactic.Ring

/-! A11. Three common neighbours of a nonedge force the product below .267.
The proof uses the signed volume of three vectors. A four-by-four Gram
determinant at the upper cap is positive by separate concavity and 32
corner tests. Three signed volumes cannot have all pair products negative. -/
namespace T17.Labels.Many
open scoped RealInnerProductSpace
noncomputable section

abbrev a : ℝ := 33/100
abbrev b : ℝ := 734/1000
abbrev c : ℝ := 267/1000

def Q (t p q r s : ℝ) :=
  (1-t^2)*(1-b^2) - p^2 - q^2 - r^2 - s^2 +
  2*t*(p*q+r*s) + 2*b*(p*r+q*s) - 2*t*b*(p*s+q*r) + (p*s-q*r)^2

def Δ (t p q : ℝ) := 1-t^2-p^2-q^2+2*t*p*q
def T (t p q r s : ℝ) := (1-t^2)*b - p*r - q*s + t*(p*s+q*r)

theorem schur (t p q r s : ℝ) :
    Δ t p q * Δ t r s - T t p q r s ^ 2 = (1-t^2) * Q t p q r s := by
  simp only [Δ,T,Q]
  ring

theorem interval_step (f : ℝ → ℝ) {l x u z : ℝ} (h : l < u) (hx : x ∈ Set.Icc l u)
    (hz : z ∈ Set.Icc a b) (hlo : 0 < f l) (hhi : 0 < f u)
    (hq : (u-l)*f x = (u-x)*f l + (x-l)*f u + (u-l)*((x-l)*(u-x)*(1-z^2))) : 0 < f x :=
  have hz' : 0 ≤ 1-z^2 := sub_nonneg.mpr
    ((pow_le_pow_left₀ ((by norm_num [a] : 0 ≤ a).trans hz.1)
      (hz.2.trans (by norm_num [b] : b ≤ 1)) 2).trans_eq (one_pow 2))
  have lo : 0 ≤ x-l := sub_nonneg.mpr hx.1
  have hi : 0 ≤ u-x := sub_nonneg.mpr hx.2
  have hpos : 0 < (u-x)*f l + (x-l)*f u :=
    if h' : x < u then add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h') hlo)
      (mul_nonneg lo hhi.le)
    else add_pos_of_nonneg_of_pos (mul_nonneg hi hlo.le)
      (mul_pos (sub_pos.mpr (h.trans_le (le_of_not_gt h'))) hhi)
  pos_of_mul_pos_right ((add_pos_of_pos_of_nonneg hpos
    (mul_nonneg (sub_nonneg.mpr h.le) (mul_nonneg (mul_nonneg lo hi) hz'))).trans_eq hq.symm) (sub_nonneg.mpr h.le)

def ends (x : ℝ) := x = a ∨ x = b

set_option maxHeartbeats 3000000 in
theorem corners {t p q r s : ℝ} (ht : t = c ∨ t = a) (hp : ends p) (hq : ends q)
    (hr : ends r) (hs : ends s) : 0 < Q t p q r s := by
  rcases ht with rfl | rfl <;> rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
    rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
  all_goals norm_num [Q,a,b,c]

def volume (x y z : V) :=
  (x 1*y 2 - x 2*y 1)*z 0 + (x 2*y 0-x 0*y 2)*z 1 + (x 0*y 1-x 1*y 0)*z 2

theorem inner_xyz (x y : V) : ⟪x,y⟫ = x 0*y 0 + x 1*y 1 + x 2*y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

set_option maxHeartbeats 1500000 in
theorem volume_prod (x y u v : V) :
    volume x y u * volume x y v =
    (⟪x,x⟫*⟪y,y⟫-⟪x,y⟫^2)*⟪u,v⟫ -
    ⟪y,y⟫*⟪x,u⟫*⟪x,v⟫ - ⟪x,x⟫*⟪y,u⟫*⟪y,v⟫ +
    ⟪x,y⟫*(⟪x,u⟫*⟪y,v⟫+⟪y,u⟫*⟪x,v⟫) := by
  simp only [volume,inner_xyz]
  ring

end
end T17.Labels.Many

