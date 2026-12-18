import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Section 7. We use two rational secants in place of the 4,040 mesh
intervals in the one-neighbour certificate. All inequalities are for reals. -/

namespace T17.Angle
open Real
noncomputable section

def a : ℝ := 33 / 100
def b : ℝ := 734 / 1000
def L : ℝ := b^2 * (1-a)^2 / ((1-a^2)*(1-b^2))
def D (p : ℝ) : ℝ := a^2 * (1-p) / ((1+p)*(1-a^2))

theorem L_lt_half : L < (1+2*a)/(2+2*a) := by norm_num [a,b,L]

theorem rad_pos {p : ℝ} (hp : p ∈ Set.Icc a b) : 0 < 1 - p^2 := by
  nlinarith [show a = 33/100 from rfl, show b = 734/1000 from rfl, hp.1, hp.2]

theorem L_mem : L ∈ Set.Ioo 0 1 := by norm_num [L, a, b, Set.mem_Ioo]

theorem D_id {p : ℝ} (hp : p ∈ Set.Icc a b) :
    (1-p^2) * D p = (a^2 / (1-a^2)) * (1-p)^2 := by
  have h : 0 < 1+p := by linarith [hp.1, show a = 33/100 from rfl]
  unfold D a
  field_simp
  ring

theorem D_mem {p : ℝ} (hp : p ∈ Set.Icc a b) : D p ∈ Set.Icc 0 1 := by
  refine ⟨le_of_mul_le_mul_left ?_ (rad_pos hp), le_of_mul_le_mul_left ?_ (rad_pos hp)⟩
  all_goals rw [D_id hp, a]
  all_goals linarith only [sq_nonneg (1-p), show 33/100 ≤ p from hp.1,
    show p ≤ 734/1000 from hp.2, show 0 ≤ (p-33/100)*(734/1000-p) from
      mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2)]

/-- The part multiplying the second tangent radius in §7. -/
def w (p : ℝ) : ℝ := √((1-p^2)*((1-D p)*(1-L))) - √((1-p^2)*(D p*L))

private theorem small_sqrt {p : ℝ} (hp : p ∈ Set.Icc a b) :
    √((1-p^2)*(D p*L)) ≤ 2682/10000*(1-p) := by
  rw [← mul_assoc, D_id hp, L, a, b, Real.sqrt_le_iff]
  constructor <;> linarith only [sq_nonneg (1-p), show p ≤ 734/1000 from hp.2]

private theorem lower_w {p l : ℝ} (hp : p ∈ Set.Icc a b)
    (hl : (l + 2682/10000*(1-p))^2 ≤
      ((1-p^2) - (a^2 / (1-a^2)) * (1-p)^2) * (1-L)) : l ≤ w p := by
  refine le_sub_iff_add_le.mpr ((add_le_add_right (small_sqrt hp) l).trans
    (Real.le_sqrt_of_sq_le ?_))
  rwa [← mul_assoc, mul_sub (1-p^2) 1, mul_one, D_id hp]

/-- On the first interval the constant bound suffices. -/
theorem left_w {p : ℝ} (hp : p ∈ Set.Icc a b) (hm : p ≤ 687/1000) :
    376/1000 ≤ w p := by
  apply lower_w hp
  unfold L a b
  linarith only [hm, show 33/100 ≤ p from hp.1, show 0 ≤ (p-33/100)*(687/1000-p) from
    mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hm)]

/-- On the upper subinterval use affine lower bounds for both factors. -/
def w₁ (p : ℝ) : ℝ := 3768/10000 - 355/1000*(p-687/1000)
def s₁ (q : ℝ) : ℝ := 679/1000 + 101/100*(734/1000-q)

theorem right_w {p : ℝ} (hp : p ∈ Set.Icc a b) (hm : 687/1000 ≤ p) :
    w₁ p ≤ w p := by
  apply lower_w hp
  unfold w₁ L a b
  linarith only [hm, show p ≤ 734/1000 from hp.2, show 0 ≤ (p-687/1000)*(734/1000-p) from
    mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hp.2)]

theorem right_s {q : ℝ} (hq : q ∈ Set.Icc a b) (hm : 687/1000 ≤ q) :
    s₁ q ≤ √(1-q^2) := by
  apply Real.le_sqrt_of_sq_le
  unfold s₁
  linarith only [hm, show q ≤ 734/1000 from hq.2, show 0 ≤ (q-687/1000)*(734/1000-q) from
    mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hq.2)]

private theorem s_min {q : ℝ} (hq : q ∈ Set.Icc a b) :
    679/1000 ≤ √(1-q^2) := Real.le_sqrt_of_sq_le (by
  linarith only [show 33/100 ≤ q from hq.1, show q ≤ 734/1000 from hq.2,
    show 0 ≤ (q-33/100)*(734/1000-q) from mul_nonneg (sub_nonneg.mpr hq.1) (sub_nonneg.mpr hq.2)])

private theorem w_min {p : ℝ} (hp : p ∈ Set.Icc a b) : 36/100 ≤ w p := by
  rcases le_total p (687/1000) with h|h
  · linarith only [left_w hp h]
  · exact le_trans (show 36/100 ≤ 3768/10000 - 355/1000*(p-687/1000) by
      linarith only [show p ≤ 734/1000 from hp.2]) (right_w hp h)

/-- A real product envelope valid for both secants. -/
theorem upper_discount {p q t : ℝ} (hp : p ∈ Set.Icc a b) (hq : q ∈ Set.Icc a b)
    (hpq : p ≤ q) (ht : t ≤ p*q - w p * √(1-q^2)) :
    t < 295/1000 ∧ (1/4 ≤ t → t + 1172/1000 < p+q) := by
  have pq_cap : p*q ≤ 734/1000*(734/1000) :=
    mul_le_mul hp.2 hq.2 (le_trans (by norm_num [a]) hq.1) (by norm_num [b])
  refine ⟨?_, fun h => ?_⟩
  · linarith only [pq_cap, ht, mul_le_mul (w_min hp) (s_min hq) (by norm_num)
      (le_trans (by norm_num) (w_min hp))]
  have hm : 687/1000 ≤ p := by
    by_contra! hlt
    linarith only [ht, h, mul_le_mul (left_w hp hlt.le) (s_min hq) (by norm_num)
      (le_trans (by norm_num) (w_min hp)), show p*q ≤ 687/1000*(734/1000) from
      mul_le_mul hlt.le hq.2 (le_trans (by norm_num [a]) hq.1) (by norm_num)]
  have hprod := mul_le_mul (right_w hp hm) (right_s hq (hm.trans hpq))
    (show 0 ≤ 679/1000 + 101/100*(734/1000-q) by linarith only [show q ≤ 734/1000 from hq.2])
    (le_trans (by norm_num) (w_min hp))
  unfold w₁ s₁ at hprod
  linarith only [ht, hprod, hm, show q ≤ 734/1000 from hq.2,
    show 0 ≤ (p-687/1000)*(734/1000-q) from mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hq.2)]

/-- C07. The radical inequality of §7 implies both conclusions with strict endpoints. -/
theorem one_common {p q t : ℝ} (hp : p ∈ Set.Icc a b) (hq : q ∈ Set.Icc a b)
    (hpq : p ≤ q)
    (ht : t ≤ p*q + √((1-p^2)*(1-q^2)) *
      (√(D p * L) - √((1-D p)*(1-L)))) :
    t < 295/1000 ∧ (1/4 ≤ t → t + 1172/1000 < p+q) := by
  refine upper_discount hp hq hpq (ht.trans (le_of_eq ?_))
  simp only [w, Real.sqrt_mul (rad_pos hp).le]
  ring

end
end T17.Angle

#print axioms T17.Angle.one_common
