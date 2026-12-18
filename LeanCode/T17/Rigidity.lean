import T17.Gap
import T17.LocalSum
import T17.RingStationary
import T17.HeightAdmissible

/-! A05 and A18. The local rigidity argument and the two regions of the small-maximum case. -/
noncomputable section
namespace T17
open scoped RealInnerProductSpace
open Finset

theorem mass_zero {P Z : Config} (hm : mass (Z-P) = 0) : Z = P :=
  funext fun i =>
    have h : ‖(Z-P) i‖^2 ≤ mass (Z-P) :=
      single_le_sum (f := fun j => ‖(Z-P) j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (h.trans_eq hm) (sq_nonneg _))))

theorem local_coercive {P Z : Config} (hP : admissible P) (hZ : admissible Z)
    (hst : stationary P) (hb : LocalBounds P) (hg : gauge P (Z-P))
    (hm : mass (Z-P) < 0.0038^2) :
    0.001 * mass (Z-P) ≤ energy Z - energy P :=
  have hsum := local_sum hP hZ hst (Local.pair_bound hP hZ hb hm.le)
  have hlow := hb.quadratic (Z-P) hg
  have hpen := radial_sq hP hZ
  have hs := mul_le_mul_of_nonneg_right hm.le (mass_nonneg (Z-P))
  by linarith only [hlow, hsum, hpen, hs, mass_nonneg (Z-P)]

theorem rigidity {P Y : Config} (hP : admissible P) (hY : minimizes Y)
    (hst : stationary P) (hb : LocalBounds P)
    (hne : gapSq (gram Y) (gram P) < 0.009001^2) : congruent Y P :=
  let ⟨g, hg, hm⟩ := align_small hb.frame hne
  have him := image_congruent Y g
  have hle := (energy_congruent him).trans_le (hY.2 _ hP)
  have hlow := local_coercive hP (admissible_congruent him hY.1) hst hb hg hm
  have he : g ∘ Y = P :=
    mass_zero (by linarith only [hle, hlow, mass_nonneg (g ∘ Y - P)])
  ⟨g.symm, Equiv.refl _, fun i =>
    (g.symm_apply_apply (Y i)).symm.trans (congrArg g.symm (congrFun he i))⟩

/-- A18. The conclusions of C13 and C14 are only used on their respective regions. -/
theorem small_max {h : ℝ} (hc : critical h) (hh : h ∈ Set.Icc H (H + 3/10^107))
    (hb : LocalBounds (X h)) {Y : Config} (hy : minimizes Y)
    (h₁₃ : nearTable (gram Y) referenceTable 0.179999 → penalized Y)
    (h₁₄ : 0.302^2 < gapSq (gram Y) referenceTable →
      106.050406066385725208 ≤ energy Y) : congruent Y (X h) :=
  have ha := X_admissible hc.1
  have hu := (hy.2 (X h) ha).trans_lt ((C01_energy_F hh).2.trans C01_ceiling)
  have hn := near_X hh
  have hbox : nearTable (gram Y) referenceTable 0.179999 :=
    Classical.byContradiction fun hno =>
      have hlow := h₁₄ (outside ha hy.1 hb.frame hn hno)
      (hu.not_ge ((show U ≤ 106.050406066385725208 by norm_num [U]).trans hlow))
  rigidity ha hy (stationary_X hc) hb (gram_near hn.symm (inside hu (h₁₃ hbox)))

end T17

