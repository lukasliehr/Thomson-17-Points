import T17.LabelsAnchorSum

/-! Directional balances and sign-aware square root estimates in C08. -/
namespace T17.Anchors
open Finset Separation Real
open scoped RealInnerProductSpace
noncomputable section

variable {Y : Config} {i j c : Label}

def normalTerm (Y : Config) (i j : Label) (n : V) (k : Label) : ℝ :=
  ⟪n,Y k⟫ * ((‖Y i - Y k‖⁻¹)^3 + (‖Y j - Y k‖⁻¹)^3)

theorem proj_normal (hs : stationary Y) {n : V} (hi : ⟪n,Y i⟫ = 0) :
    ∑ k, ⟪n,Y k⟫ * (‖Y i - Y k‖⁻¹)^3 = 0 := by
  simpa only [inner_sum,real_inner_smul_right,inner_sub_right,hi,zero_mul,sub_zero,
    inner_zero_right,mul_comm] using congrArg (fun z : V => ⟪n,z⟫) (hs i)

theorem normal_zero (hs : stationary Y) (hij : i ≠ j)
    {n : V} (hi : ⟪n,Y i⟫ = 0) (hj : ⟪n,Y j⟫ = 0) :
    ∑ k ∈ others i j, normalTerm Y i j n k = 0 := by
  simp only [sum_anchors hij,normalTerm,hi,hj,zero_mul,sub_zero,mul_add,sum_add_distrib,
    proj_normal hs hi,proj_normal hs hj,add_zero]

/-- The leading balances in the marked triples have zero total. -/
def baseCorrection (Y : Config) (i j : Label) (op : ℝ) (k : Label) :=
  op * openingTerm Y i j k

theorem base_zero (ha : admissible Y) (hs : stationary Y) (hij : i ≠ j) (op : ℝ) :
    ∑ k ∈ others i j, baseCorrection Y i j op k = 0 := by
  simp only [baseCorrection, ← mul_sum, opening_zero ha hs hij, mul_zero]

def oneCorrection (Y : Config) (i j c : Label) (n : V) (op z q μ : ℝ) (k : Label) :=
  baseCorrection Y i j op k + z * normalTerm Y i j n k +
  q * ((if k = c then (1:ℝ) else 0) - 1/15) +
  μ * ((if k = c then 1.422-gram Y i c-gram Y j c else 0) +
    (gram Y i j + 1.172 - 1.422) / 15)

theorem one_nonpos (ha : admissible Y) (hs : stationary Y) (hij : i ≠ j)
    (hc : c ∈ others i j) {n : V} (hi : ⟪n,Y i⟫ = 0) (hj : ⟪n,Y j⟫ = 0)
    (op z q : ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (hgeo : gram Y i j + 1.172 < gram Y i c + gram Y j c) :
    ∑ k ∈ others i j, oneCorrection Y i j c n op z q μ k ≤ 0 := by
  simp only [oneCorrection,sum_add_distrib,base_zero ha hs hij,charge_zero hij hc,
    zero_add,add_zero]
  exact add_nonpos (by rw [← mul_sum,normal_zero hs hij hi hj,mul_zero]) (penalty_nonpos hij hc hμ hgeo)

/-- A verified secant and tangent for an interval of the radical. -/
theorem radical_bounds {l u D : ℝ} (hl : 0 ≤ l) (hl' : l < u)
    (hlD : l^2 ≤ D) (hDu : D ≤ u^2) :
    (D+l*u)/(l+u) ≤ √D ∧ √D ≤ (D+(l+u)^2/4)/(l+u) :=
  have hx : 0 < l+u := add_pos_of_nonneg_of_pos hl (hl.trans_lt hl')
  have hD : 0 ≤ D := (sq_nonneg _).trans hlD
  have ha := le_sqrt_of_sq_le hlD
  have hb := sqrt_le_iff.mpr ⟨hl.trans hl'.le,hDu⟩
  ⟨(div_le_iff₀ hx).mpr (by nlinarith only [sq_sqrt hD,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]),
   (le_div_iff₀ hx).mpr (by nlinarith only [sq_sqrt hD,sq_nonneg (√D-(l+u)/2)])⟩

theorem signed_radical {l u D p q : ℝ} (hl : 0 ≤ l) (hl' : l < u)
    (hlD : l^2 ≤ D) (hDu : D ≤ u^2)
    (h : 0 ≤ p + q * (if 0 ≤ q then (D+l*u)/(l+u) else (D+(l+u)^2/4)/(l+u))) :
    0 ≤ p + q * √D :=
  have bounds := radical_bounds hl hl' hlD hDu
  h.trans (add_le_add le_rfl
    (if hq : 0 ≤ q then by
       simpa only [hq,if_true] using mul_le_mul_of_nonneg_left bounds.1 hq
     else by
       simpa only [if_neg hq] using mul_le_mul_of_nonpos_left bounds.2 (le_of_not_ge hq)))

end
end T17.Anchors

