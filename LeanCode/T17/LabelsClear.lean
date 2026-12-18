import T17.LabelsOrdinary

/-! Clear all cubed chord denominators in the C08 ordinary slack. -/
namespace T17.Anchors.Local
open T17.Inner Real
noncomputable section

def scaledTerm (w : Witness) (d y r s t : ℝ) :=
  d * root w r s t + multiplier w r * (y * (t-r*s))

def scaledPair (w : Witness) (d x r : ℝ) :=
  (2-2*r) * x - (scaledTerm w d x r r 1 + scaledTerm w d x r r 1) -
    d * (2 * Rank.Zonal.total (weights w) r)

def poly (w : Witness) (d x y z r s t : ℝ) :=
  scaledPair w d x r / 15 + scaledPair w d y s / 15 + scaledPair w d z t / 15 -
    (scaledTerm w d y r s t + scaledTerm w d x s r t +
     scaledTerm w d z r t s + scaledTerm w d x t r s +
     scaledTerm w d z s t r + scaledTerm w d y t s r) -
    d * (bound w + τ w + 17 * Rank.Zonal.mass (weights w) / 680)

variable {d x y z r s t : ℝ}

theorem term_scale (w : Witness) (d r s t : ℝ) :
    scaledTerm w d (d * (coul s)^3) r s t = d * term w r s t := by
  unfold scaledTerm term
  ring

theorem pair_scale (w : Witness) (d : ℝ) (hr : r < 1) :
    scaledPair w d (d * (coul r)^3) r = d * pairTerm w r := by
  rw [scaledPair,term_scale,pairTerm]
  linear_combination (d*coul r) * RingSlope.coul_sq hr

theorem poly_scale (w : Witness) (d : ℝ) (hr : r < 1) (hs : s < 1) (ht : t < 1) :
    poly w d (d * (coul r)^3) (d * (coul s)^3) (d * (coul t)^3) r s t = d * L w r s t := by
  rw [poly,pair_scale w d hr,pair_scale w d hs,pair_scale w d ht,
    term_scale,term_scale,term_scale,term_scale,term_scale,term_scale,L]
  ring

def plain (w : Witness) (x y z : ℝ) :=
  poly w ((x*y*z)^3) ((y*z)^3) ((x*z)^3) ((x*y)^3)
    (1-x^2/2) (1-y^2/2) (1-z^2/2)

def chord (r : ℝ) := √(2-2*r)

theorem chord_pos (h : r < 1) : 0 < chord r :=
  sqrt_pos.mpr (by linarith only [h])

theorem chord_back (h : r < 1) :
    1 - (chord r)^2 / 2 = r := by
  rw [chord,sq_sqrt (by linarith only [h])]
  ring

theorem clear_three (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (y*z)^3 = (x*y*z)^3 * (x⁻¹)^3 ∧
    (x*z)^3 = (x*y*z)^3 * (y⁻¹)^3 ∧
    (x*y)^3 = (x*y*z)^3 * (z⁻¹)^3 := by
  field_simp
  exact ⟨trivial,trivial,trivial⟩

theorem plain_eq (w : Witness) (hr : r < 1) (hs : s < 1) (ht : t < 1) :
    plain w (chord r) (chord s) (chord t) =
      (chord r * chord s * chord t)^3 * L w r s t :=
  have he := clear_three (chord_pos hr) (chord_pos hs) (chord_pos ht)
  by rw [plain,chord_back hr,chord_back hs,chord_back ht,he.1,he.2.1,he.2.2]
     exact poly_scale w _ hr hs ht

end
end T17.Anchors.Local

