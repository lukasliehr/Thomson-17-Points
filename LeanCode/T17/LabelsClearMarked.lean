import T17.LabelsGain
import T17.LabelsClear

/-! C08. Polynomial and radical parts of the two marked tests. -/
namespace T17.Anchors.Local
open T17.Labels.Many Real
noncomputable section

/-- Multipliers d,x,y,z represent the product of the three cubed chord
lengths, and the same product with the chord of r, s or t removed. -/
def P (w : Witness) (d x y z t r s : ℝ) :=
  poly w d z x y t r s + d * (680 * τ w / 15 + gain w t r s (Δ t r s)) +
    ((w.opening:ℝ)/2^52) *
      ((s-t*r)*x + (r-t*s)*y + (1+t)*(2-2*t)*z/15)

def R (w : Witness) (d t r s : ℝ) := d * normalPart w t r s (Δ t r s)

def P₁ (w : Witness) (d x y z t r s : ℝ) (h : Bool) :=
  P w d x y z t r s + d * (
    ((w.charge:ℝ)/2^52 + 0.082*(t-1/4)) * ((if h then (1:ℝ) else 0) - 1/15) +
    ((w.mult:ℝ)/2^52) * ((if h then 1.422-r-s else 0) + (t+1.172-1.422)/15))

def R₁ (w : Witness) (d x y t r s : ℝ) :=
  R w d t r s + (w.normal:ℝ)/2^52 * base w * (x+y)

variable {t r s u : ℝ}

theorem zero_scale (w : Witness) (d : ℝ) (h₀ : 0 < 1-t^2)
    (ht : t < 1) (hr : r < 1) (hs : s < 1) (hd : (√(1-t^2)*u)^2 = Δ t r s) :
    P w d (d*(coul r)^3) (d*(coul s)^3) (d*(coul t)^3) t r s +
      (√(1-t^2)*u) * R w d t r s = d * M₀ w t r s u := by
  rw [P,R,poly_scale w d ht hr hs,M₀,unmarked,boost_eq w r s h₀ hd,opening]
  linear_combination (d*coul t*((w.opening:ℝ)/2^52)*(1+t)/15) * RingSlope.coul_sq ht

theorem one_scale (w : Witness) (d : ℝ) (h₀ : 0 < 1-t^2)
    (ht : t < 1) (hr : r < 1) (hs : s < 1) (hd : (√(1-t^2)*u)^2 = Δ t r s) (h : Bool) :
    P₁ w d (d*(coul r)^3) (d*(coul s)^3) (d*(coul t)^3) t r s h +
      (√(1-t^2)*u) * R₁ w d (d*(coul r)^3) (d*(coul s)^3) t r s = d * M₁ w t r s u h := by
  have h1 : P w d (d*(coul r)^3) (d*(coul s)^3) (d*(coul t)^3) t r s +
      (√(1-t^2)*u)*R w d t r s = d*(unmarked w t r s u + (w.opening:ℝ)/2^52 * opening t r s) :=
    zero_scale w d h₀ ht hr hs hd
  rw [P₁,R₁,M₁]
  linear_combination h1

end
end T17.Anchors.Local

