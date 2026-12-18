import T17.ExteriorPenalty
import T17.ExteriorAccount
import T17.LinksExterior

/-! # C14 stationary comparison

The force polynomials and the exact center penalty enter the labelled
three-point comparison. The remaining inputs are the pair-domain laws
and the three-point positive forms with their residual bounds.
-/
namespace T17.Exterior
noncomputable section
open T17.Inner

def pairExtra (Y : Config) (i k : I) : ℝ :=
  sym (diag Y) i k - penalty Y i k

def tripleExtra (Y : Config) := shares (mixedPair Y)

private theorem charged {Y : Config} (ha : admissible Y) (hb : boxes Y)
    {i k : I} (hik : i ≠ k) :
    sym (accum (poly Y)) i k - penalty Y i k ≤
      sym (accum (force Y)) i k + 72 * tiny - sqerr Y i k / 10000 :=
  have h₁ := err_pair ha hb hik
  have h₂ := penalty_lower hb hik
  by
    unfold sym
    linarith only [h₁,h₂]

theorem signed_control {Y : Config} (ha : admissible Y) (hs : stationary Y)
    (hb : boxes Y) :
    pairs (pairExtra Y) + triples (tripleExtra Y) ≤
      289 * (72 * tiny) - gapSq (gram Y) centers / 10000 :=
  have h := pairs_mono (f := fun i k => sym (accum (poly Y)) i k - penalty Y i k)
    (g := fun i k => sym (accum (force Y)) i k + 72 * tiny - sqerr Y i k / 10000)
    (fun _ _ hik => charged ha hb hik.ne)
  have h' := pairs_constant_le (show 0 ≤ 72 * tiny by norm_num [tiny])
  by
    rw [pairs_sub, pairs_sub, pairs_add, pairs_scale, poly_split, zero_forces ha hs, exact_gap ha] at h
    unfold pairExtra tripleExtra
    rw [pairs_sub]
    linarith only [h,h']

/-- An exact rational lower bound for the labelled three-point comparison
with the stationary polynomial modifications from the force data. -/
def bottom : ℝ := 106.050396966337890877

theorem on_box {Y : Config} (ha : admissible Y) (hs : stationary Y)
    (hb : boxes Y) (hD : 0.302^2 < gapSq (gram Y) referenceTable)
    (hB : bottom ≤ energy Y + pairs (pairExtra Y) + triples (tripleExtra Y)) :
    106.050406066385725208 ≤ energy Y :=
  have hc := signed_control ha hs hb
  have hd := gap_lower hD
  by linarith only [hB, hc, hd, show bottom = 106.050396966337890877 from rfl,
    show tiny = 1 / (10:ℝ)^13 from rfl]

theorem capped_of_gram {Y : Config} (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.734) :
    Labels.capped Y :=
  fun _ _ h => (hc _ _ (Labels.order.symm.injective.ne h)).trans (by norm_num)

/-- Reduction on one of the 33 labelled graphs. The two geometric inputs
are the no-common-neighbor exclusion and the angular laws at six-stars. -/
theorem of_base {Y : Config} {row : Labels.Row}
    (ha : admissible Y) (hs : stationary Y) (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.734)
    (hr : row ∈ Labels.targets) (hy : Labels.realizes Y row.additions)
    (hb : Labels.below Y (40/100)) (hD : 0.302^2 < gapSq (gram Y) referenceTable)
    (hz : Labels.noCommon Y row.additions) (hang : Labels.starLaws Y row)
    (hB : boxes Y → bottom ≤ energy Y + pairs (pairExtra Y) + triples (tripleExtra Y)) :
    106.050406066385725208 ≤ energy Y :=
  let hbox := Labels.exterior_boxes hr ha hy (capped_of_gram hc) hb hz hang
  on_box ha hs hbox hD (hB hbox)

end
end T17.Exterior
