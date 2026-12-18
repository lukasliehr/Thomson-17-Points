import T17.CountSumModel

/-! All six directed corners, radial lower bounds, and the aggregate
inequality with the affine count and local losses still visible. -/
noncomputable section
namespace T17.Counts.Data
open T17.Inner Rank

variable {D : Data} {Y : Config} {i j k : I}

private theorem force_error {u x y x' y' b e : ℝ}
    (hu : |u| ≤ 1) (hx : |x| ≤ b) (hy : |y-y'| ≤ e) (he : x' = x * (y' * u)) :
    u*x*y - b*e ≤ x' :=
  have h₁ : |u*x| ≤ b := (abs_mul u x).trans_le
    ((mul_le_mul_of_nonneg_right hu (abs_nonneg x)).trans ((one_mul |x|).trans_le hx))
  have h₂ : |u*x*(y-y')| ≤ b*e := (abs_mul _ _).trans_le
    (mul_le_mul h₁ hy (abs_nonneg _) ((abs_nonneg _).trans hx))
  by linarith only [he,(abs_le.mp h₂).2]

theorem Inputs.corner (h : D.Inputs Y) (a : i ≠ j) (b : i ≠ k) :
    (D.model Y).mixed Y i j k ≤ D.term (tag Y i j) (tag Y i k) (tag Y j k) :=
  have he : |(D.inv (tag Y i k).e).approx (tag Y i k).t - ‖Y i-Y k‖⁻¹^3| ≤
      (D.inv (tag Y i k).e).loss := by
    simpa only [root_distance h.adm] using h.prep.deriv (tag_allowed h.adm h.cap b)
  have hf : D.correction (tag Y i j) (tag Y i k) (tag Y j k) ≤ mixedForce Y (D.weights Y) i j k :=
    force_error (mixed_abs h.adm i j k) (h.prep.coeff (tag_allowed h.adm h.cap a))
      he (mixed_eq Y (D.weights Y) a)
  sub_le_sub (D.root Y i j k a b).le hf

theorem Inputs.mixed_bound (h : D.Inputs Y) (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
    rootMixed ((D.model Y).mixed Y) i j k ≤ D.mixed (tag Y i j) (tag Y i k) (tag Y j k) :=
  have h₁ := h.corner a b
  have h₂ := h.corner b a
  have h₃ := h.corner a.symm c
  have h₄ := h.corner c a.symm
  have h₅ := h.corner b.symm c.symm
  have h₆ := h.corner c.symm b.symm
  by
    simp only [tag_swap Y j i,tag_swap Y k i,tag_swap Y k j] at h₂ h₃ h₄ h₅ h₆
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄) h₅) h₆

def bonus (D : Data) (Y : Config) (i j k : I) :=
  D.credit (tag Y i j) (tag Y i k) (tag Y j k)

theorem Inputs.comparison (h : D.Inputs Y) (hc : D.Checked) (i j k : I)
    (a : i < j) (b : j < k) :
    (D.model Y).c + rootMixed ((D.model Y).mixed Y) i j k ≤
      shares (fun u v _ => (D.model Y).pairPart Y u v / 15) i j k + D.bonus Y i j k :=
  have c := (a.trans b).ne
  have ht := hc _ _ _ (tag_allowed h.adm h.cap a.ne) (tag_allowed h.adm h.cap c)
    (tag_allowed h.adm h.cap b.ne) (Bern.gram_det h.adm i j k)
  have hm := h.mixed_bound a.ne c b.ne
  by
    rw [shares,D.pair_eq h.adm i j a.ne,D.pair_eq h.adm i k c,D.pair_eq h.adm j k b.ne,
      show (D.model Y).c = D.c/2^49 from rfl,bonus]
    linarith only [hm, show 0 ≤ -D.c/2^49 +
      (D.pair (tag Y i j)+D.pair (tag Y i k)+D.pair (tag Y j k))/15 +
      D.credit (tag Y i j) (tag Y i k) (tag Y j k) - D.mixed (tag Y i j) (tag Y i k) (tag Y j k)
      from ht]

theorem Inputs.aggregate (h : D.Inputs Y) (hs : stationary Y) (hc : D.Checked) :
    680 * D.c / 2^49 - 17 * ((D.Z.map fun n => n^2).sum : ℕ) / (2^49 : ℝ)^2 ≤
      energy Y + triples (D.bonus Y) :=
  let m := D.model Y
  have htotal := account (Y := Y) (fun u v _ => m.pairPart Y u v / 15)
    (rootMixed (m.mixed Y)) (fun _ _ _ => m.c) (D.bonus Y)
    (rootPair (m.mixed Y)) (fun i j => 2 * Zonal.total m.z (gram Y i j))
    (fun _ _ => 0) (fun _ _ => 0) (rootConst (m.mixed Y)) (17 * Zonal.mass m.z)
    (corrected_pos h.adm hs m.roots m.st) (Zonal.charge m.z h.adm)
    (m.pair_bound Y h.adm (D.weights_swap Y) h.pair) (h.comparison hc)
  by
    rw [triple_const,D.zero,show pairs (fun _ _ => 0) = 0 by simp [pairs],
      show m.c = D.c/2^49 from rfl,show m.z = D.z from rfl,h.prep.mass] at htotal
    linarith only [htotal]

end T17.Counts.Data
