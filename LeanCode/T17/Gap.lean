import T17.BracketComplete
import T17.Motion

/-! Transfer the two Gram thresholds of Sections 3 and 14.
Using all ordered pairs makes this independent of an enumeration of the 136 pairs. -/
noncomputable section
namespace T17
open scoped RealInnerProductSpace
open Finset

def referenceTable : Products := fun i j => referenceGram (referenceIndex i) (referenceIndex j)
def nearTable (A B : Products) (ε : ℝ) : Prop := ∀ i j, |A i j - B i j| ≤ ε

theorem near_X {h : ℝ} (hh : h ∈ Set.Icc H (H + 3/10^107)) :
    nearTable (gram (X h)) referenceTable (1/10^103) :=
  fun i j => (C01_reference hh i j).le

theorem nearTable.symm {A B : Products} {ε : ℝ} (h : nearTable A B ε) :
    nearTable B A ε := fun i j => (abs_sub_comm _ _).trans_le (h i j)

theorem nearTable.bound {A B : Products} {ε : ℝ} (h : nearTable A B ε) :
    gapSq A B ≤ 289 * ε^2 / 2 :=
  have he : (∑ _ : Fin 17, ∑ _ : Fin 17, ε^2) = 289 * ε^2 := by norm_num [← mul_assoc]
  have hc : ∀ i j, (A i j - B i j)^2 ≤ ε^2 :=
    fun i j => sq_le_sq' (abs_le.mp (h i j)).1 (abs_le.mp (h i j)).2
  div_le_div_of_nonneg_right ((sum_le_sum fun i _ => sum_le_sum fun j _ => hc i j).trans_eq he)
    (by norm_num)

private theorem split_bound (a b c : ℝ) :
    (a-c)^2 ≤ 1.000001 * (a-b)^2 + 1000001 * (b-c)^2 := by
  linarith only [sq_nonneg ((a-b)-1000000*(b-c))]

/-- Weighted triangle estimate, keeping the small rounding error explicit. -/
theorem gap_transfer (A B C : Products) :
    gapSq A C ≤ 1.000001 * gapSq A B + 1000001 * gapSq B C :=
  have h : (∑ i, ∑ j, (A i j - C i j)^2) ≤
        1.000001 * (∑ i, ∑ j, (A i j - B i j)^2) +
        1000001 * (∑ i, ∑ j, (B i j - C i j)^2) := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => split_bound _ _ _
  by
    unfold gapSq
    linarith only [h]

private theorem near_one {A B C : Products} (h : nearTable B C (1/10^103))
    (ha : gapSq A B ≤ 0.302^2) : gapSq A C < 0.302001^2 := by
  linarith only [gap_transfer A B C, h.bound, ha]

theorem gram_near {A B C : Products} (h : nearTable B C (1/10^103))
    (ha : gapSq A B < 0.009^2) : gapSq A C < 0.009001^2 := by
  linarith only [gap_transfer A B C, h.bound, ha]

/-- Abstract form of C13, with the error centers in the same order as the Gram array. -/
def penalized (Y : Config) : Prop :=
  ∃ τ : Products, nearTable τ referenceTable (1/10^9) ∧
    106.050404796892983531 ≤ energy Y - gapSq (gram Y) τ / 2500

theorem inside {Y : Config} (hu : energy Y < U) (hc : penalized Y) :
    gapSq (gram Y) referenceTable < 0.009^2 :=
  let ⟨τ, he, hlo⟩ := hc
  have hu' : energy Y < 106050404829 / 10^9 := hu
  by linarith only [gap_transfer (gram Y) τ referenceTable, he.bound, hlo, hu']
/-- Use the coarse frame estimate to be on the increasing branch, then the sharp one. -/
private theorem improve {D δ t : ℝ} (h₁ : 5.64 * D ≤ 3 * δ)
    (h₂ : D * (5.64 - D / 2) ≤ δ) (hd : δ < 1) (ht : t < 5.64)
    (he : δ < t * (5.64 - t / 2)) : D < t :=
  have hsmall : D < 5.64 := by linarith only [h₁, hd]
  lt_of_not_ge fun h =>
    have hp := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 2*5.64 - D - t by linarith only [hsmall, ht])
    by linarith only [hp, h₂, he]

theorem align_small {P : Config} (hf : frameLower P 5.64) {Y : Config}
    (he : gapSq (gram Y) (gram P) < 0.009001^2) :
    ∃ g : V ≃ₗᵢ[ℝ] V, gauge P (g ∘ Y - P) ∧ mass (g ∘ Y - P) < 0.0038^2 :=
  let ⟨g, hs, h₁, h₂⟩ := alignment hf Y
  ⟨g, hs, improve h₁ h₂ (by linarith only [he]) (by norm_num) (by linarith only [he])⟩

theorem image_congruent (Y : Config) (g : V ≃ₗᵢ[ℝ] V) : congruent (g ∘ Y) Y :=
  ⟨g, Equiv.refl _, fun _ => rfl⟩

theorem product_movement {P Z : Config} (hP : admissible P) (hZ : admissible Z) (i j : Fin 17) :
    (gram Z i j - gram P i j)^2 ≤ 2 * mass (Z-P) :=
  if h : i = j then by
    simpa [gram, h, real_inner_self_eq_norm_sq, hP.2, hZ.2] using
      (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (mass_nonneg (Z-P)))
  else Local.gram_change hP hZ h

/-- Section 14.1. Outside the coordinate box the squared Gram distance exceeds .302². -/
theorem outside {P Y : Config} (hP : admissible P) (hY : admissible Y)
    (hf : frameLower P 5.64) (hn : nearTable (gram P) referenceTable (1/10^103))
    (ho : ¬nearTable (gram Y) referenceTable 0.179999) :
    0.302^2 < gapSq (gram Y) referenceTable :=
  lt_of_not_ge fun h =>
    let ⟨g, _, h₁, h₂⟩ := alignment hf Y
    have he := near_one hn.symm h
    have hd : mass (g ∘ Y - P) < 0.179998^2/2 :=
      improve h₁ h₂ (by linarith only [he]) (by norm_num) (by linarith only [he])
    have hz := admissible_congruent (image_congruent Y g) hY
    ho fun i j =>
      have hm := product_movement hP hz i j
      have hs : (gram Y i j - gram P i j)^2 < 0.179998^2 :=
        ((show (gram Y i j - gram P i j)^2 =
          (gram (g ∘ Y) i j - gram P i j)^2 by rw [gram_map]).trans_le hm).trans_lt
          (by linarith only [hd])
      have hb := abs_lt_of_sq_lt_sq' hs (by norm_num)
      (abs_sub_le _ (gram P i j) _).trans
        (by linarith only [abs_lt.mpr hb, hn i j])

end T17

