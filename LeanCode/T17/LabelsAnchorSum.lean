import T17.LabelsAnchors
import T17.SeparationAnchors
import Mathlib.Tactic.Linarith

/-! The energy bookkeeping for anchored comparisons on a closed band.
Each endpoint uses its own unmarked inequalities, matrix and force terms. -/
namespace T17.Anchors
open Finset Separation
noncomputable section

variable {Y : Config} {i j : Label} {w : Witness}

def openingTerm (Y : Config) (i j k : Label) : ℝ :=
  residual Y i j k + (1 + gram Y i j) * ‖Y i - Y j‖⁻¹ / 15

theorem opening_zero (ha : admissible Y) (hs : stationary Y) (hij : i ≠ j) :
    ∑ k ∈ others i j, openingTerm Y i j k = 0 := by
  simp only [openingTerm, sum_add_distrib, sum_const, others_card hij, nsmul_eq_mul,
    Nat.cast_ofNat]
  linarith only [anchor_balance ha hs hij]

/-- Scalar balances for a unique common neighbour c. -/
theorem charge_zero (hij : i ≠ j) {c : Label} (hc : c ∈ others i j) (q : ℝ) :
    ∑ k ∈ others i j, q * ((if k = c then (1:ℝ) else 0) - 1/15) = 0 := by
  simp only [← mul_sum, sum_sub_distrib, sum_ite_eq', if_pos hc, sum_const, others_card hij,
    nsmul_eq_mul, Nat.cast_ofNat]
  norm_num

theorem penalty_nonpos (hij : i ≠ j) {c : Label} (hc : c ∈ others i j)
    {μ r s t : ℝ} (hμ : 0 ≤ μ) (hgeo : t + 1.172 < r + s) :
    ∑ k ∈ others i j, μ * ((if k = c then 1.422-r-s else 0) +
      (t + 1.172 - 1.422) / 15) ≤ 0 := by
  simp only [← mul_sum, sum_add_distrib, sum_ite_eq', if_pos hc, sum_const, others_card hij,
    nsmul_eq_mul, Nat.cast_ofNat]
  exact mul_nonpos_of_nonneg_of_nonpos hμ (by linarith only [hgeo])

/-- There are 15 marked and 665 ordinary triples. A proof of the
accounting formula and pointwise ordinary inequalities remains required. -/
structure Account (Y : Config) (i j : Label) (w : Witness) where
  ordinary : Fin 665 → ℝ
  marked : Label → ℝ
  lower : 680 * bound w + (∑ k, ordinary k) + (∑ k ∈ others i j, marked k) ≤ energy Y
  nonneg : ∀ k, 0 ≤ ordinary k

theorem negative_marked (hw : w ∈ witnesses) (a : Account Y i j w) (hu : energy Y ≤ U) :
    ∑ k ∈ others i j, a.marked k < 0 :=
  have ho : 0 ≤ ∑ k, a.ordinary k := sum_nonneg fun k _ => a.nonneg k
  by linarith only [ho, positive_budget hw, a.lower, hu]

theorem one_anchor_exclusion (hw : w ∈ witnesses) (a : Account Y i j w)
    (hm : ∀ k ∈ others i j, 0 ≤ a.marked k) : U < energy Y :=
  lt_of_not_ge fun hu => (negative_marked hw a hu).not_ge (sum_nonneg hm)

theorem band_exclusion {w₀ w₁ : Witness} (hw₀ : w₀ ∈ witnesses) (hw₁ : w₁ ∈ witnesses)
    (a : Account Y i j w₀) (b : Account Y i j w₁)
    {l t u : ℝ} (hlt : l ≤ t) (htu : t ≤ u) (hlu : l < u)
    (hm : ∀ k ∈ others i j, 0 ≤ (u-t)*a.marked k + (t-l)*b.marked k) :
    U < energy Y :=
  lt_of_not_ge fun hu =>
    have ha := negative_marked hw₀ a hu
    have hb := negative_marked hw₁ b hu
    have hg : 0 ≤ (u-t) * (∑ k ∈ others i j, a.marked k) +
        (t-l) * (∑ k ∈ others i j, b.marked k) := by
      simpa only [sum_add_distrib, mul_sum] using sum_nonneg hm
    if ht : t < u then
      (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr ht) ha)
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlt) hb.le)).not_ge hg
    else
      have h : l < t := hlu.trans_le (le_of_not_gt ht)
      (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr htu) ha.le)
        (mul_neg_of_pos_of_neg (sub_pos.mpr h) hb)).not_ge hg

end
end T17.Anchors

