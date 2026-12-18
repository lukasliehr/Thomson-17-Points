import T17.MarkedFormula

/-! Rational enclosures of the Gram radical. A list of positive
interpolation points a gives a sign from ∏ (√D - a)^2. Multiplication by
√D gives the other sign. Thus one can certify √D without rounding it in
every subdivision cell. -/
noncomputable section
namespace T17.Anchors.MarkCode
open Real T17.Anchors.Local

structure Enclosure (d : ℝ) where
  b : ℝ
  a : ℝ
  pos : 0 < b
  nn : 0 ≤ a
  hi : √d * a ≤ b

variable {d p q : ℝ}

def first (d : ℝ) : Enclosure d := ⟨1,0,by norm_num,by norm_num,by simp⟩

def Enclosure.extend (h : Enclosure d) (hd : 0 ≤ d) {r : ℝ} (hr : 0 < r) :
    Enclosure d where
  b := (d+r^2)*h.b + 2*r*d*h.a
  a := (d+r^2)*h.a + 2*r*h.b
  pos := add_pos_of_pos_of_nonneg
    (mul_pos (add_pos_of_nonneg_of_pos hd (pow_pos hr 2)) h.pos)
    (mul_nonneg (by positivity) h.nn)
  nn := add_nonneg (mul_nonneg (by positivity) h.nn) (mul_pos (by positivity) h.pos).le
  hi :=
    have h₁ := mul_nonneg (sq_nonneg (√d-r)) (sub_nonneg.mpr h.hi)
    have h₂ := congrArg (fun z => z * (h.b - √d*h.a + 2*r*h.a)) (sq_sqrt hd)
    by linarith only [h₁,h₂]

theorem Enclosure.positive (h : Enclosure d) (hd : 0 ≤ d) {r : ℝ} (hr : 0 < r) :
    0 < (h.extend hd hr).a :=
  add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) h.nn) (mul_pos (by positivity) h.pos)

theorem Enclosure.lo (h : Enclosure d) (hd : 0 ≤ d) : d*h.a ≤ √d*h.b :=
  have e := mul_le_mul_of_nonneg_left h.hi (sqrt_nonneg d)
  by simpa only [← mul_assoc,Real.mul_self_sqrt hd] using e

theorem Enclosure.sound (h : Enclosure d) (hd : 0 ≤ d) (ha : 0 < h.a)
    (hl : 0 ≤ p*h.b + q*(d*h.a)) (hu : 0 ≤ p*h.a + q*h.b) :
    Sign p q d :=
  sign_of_nonneg hd <|
    if hq : 0 ≤ q then
      nonneg_of_mul_nonneg_left
        (by linarith only [hl,mul_le_mul_of_nonneg_left (h.lo hd) hq]) h.pos
    else
      nonneg_of_mul_nonneg_left
        (by linarith only [hu,mul_le_mul_of_nonpos_left h.hi (le_of_not_ge hq)]) ha

theorem Enclosure.both (h : Enclosure d) (hd : 0 ≤ d) (ha : 0 < h.a)
    (hl : 0 ≤ p*h.b + q*(d*h.a)) (hu : 0 ≤ p*h.a + q*h.b)
    {unique : Bool}
    (h' : unique = false → 0 ≤ p*h.b - q*(d*h.a) ∧ 0 ≤ p*h.a - q*h.b) :
    Both p q d unique :=
  ⟨h.sound hd ha hl hu,fun hs => h.sound hd ha
    (by simpa only [neg_mul,← sub_eq_add_neg] using (h' hs).1)
    (by simpa only [neg_mul,← sub_eq_add_neg] using (h' hs).2)⟩

end T17.Anchors.MarkCode
