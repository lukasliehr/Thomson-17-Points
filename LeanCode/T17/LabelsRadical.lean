import T17.LabelsClearMarked

/-! C08. Real polynomial obligations on three chord intervals.
The signed radical is removed by a pair of polynomial alternatives. -/
namespace T17.Anchors.Local
open Real T17.Labels.Many Separation
noncomputable section

/-- Criterion for p + q√D ≥ 0. The second case allows p to be negative. -/
def Sign (p q D : ℝ) : Prop :=
  (0 ≤ p ∧ (0 ≤ q ∨ q^2*D ≤ p^2)) ∨ (0 ≤ q ∧ p^2 ≤ q^2*D)

def Both (p q D : ℝ) (unique : Bool) : Prop :=
  Sign p q D ∧ (unique = false → Sign p (-q) D)

theorem sign_sound {p q D : ℝ} (hd : 0 ≤ D) (h : Sign p q D) : 0 ≤ p + q*√D :=
  have hs : (q*√D)^2 = q^2*D := by rw [mul_pow,sq_sqrt hd]
  h.elim
    (fun ⟨hp,hq⟩ => hq.elim (fun hn => add_nonneg hp (mul_nonneg hn (sqrt_nonneg _)))
      (fun he =>
        have h1 : |q*√D| ≤ p := (sq_le_sq.mp (hs.le.trans he)).trans_eq (abs_of_nonneg hp)
        by linarith only [neg_le_of_abs_le h1]))
    (fun ⟨hq,he⟩ =>
      have hp : 0 ≤ q*√D := mul_nonneg hq (sqrt_nonneg _)
      have h1 : |p| ≤ q*√D := (sq_le_sq.mp (he.trans_eq hs.symm)).trans_eq (abs_of_nonneg hp)
      by linarith only [neg_le_of_abs_le h1])

theorem both_sound {p q v D : ℝ} {u : Bool} (h : Both p q D u)
    (he : v^2 = D) (hp : u = true → 0 ≤ v) : 0 ≤ p + v*q :=
  have hd := (sq_nonneg v).trans_eq he
  if hv : 0 ≤ v then
    have hroot : √D = v := he ▸ sqrt_sq hv
    by simpa only [hroot,mul_comm q v] using sign_sound hd h.1
  else
    have hu : u = false := Bool.eq_false_iff.mpr fun e => hv (hp e)
    have hroot : √D = -v := he ▸ sqrt_sq_eq_abs _ |>.trans (abs_of_neg (lt_of_not_ge hv))
    by simpa only [hroot,neg_mul_neg,mul_comm q v] using sign_sound hd (h.2 hu)

def numerator (w : Witness) (x y z : ℝ) :=
  P w ((x*y*z)^3) ((y*z)^3) ((x*z)^3) ((x*y)^3) (pairT z) (pairT x) (pairT y)

def oddPart (w : Witness) (x y z : ℝ) :=
  R w ((x*y*z)^3) (pairT z) (pairT x) (pairT y)

def numeratorOne (x y z : ℝ) (u : Bool) :=
  P₁ (data oneAt) ((x*y*z)^3) ((y*z)^3) ((x*z)^3) ((x*y)^3)
    (pairT z) (pairT x) (pairT y) u

def oddPartOne (x y z : ℝ) :=
  R₁ (data oneAt) ((x*y*z)^3) ((y*z)^3) ((x*z)^3)
    (pairT z) (pairT x) (pairT y)

variable {t r s u : ℝ}

theorem reduce_zero (w : Witness) (h₀ : 0 < 1-t^2)
    (ht : t < 1) (hr : r < 1) (hs : s < 1) (hd : (√(1-t^2)*u)^2 = Δ t r s) :
    numerator w (chord r) (chord s) (chord t) +
      (√(1-t^2)*u) * oddPart w (chord r) (chord s) (chord t) =
      (chord r * chord s * chord t)^3 * M₀ w t r s u :=
  have he := clear_three (chord_pos hr) (chord_pos hs) (chord_pos ht)
  by simpa only [numerator,oddPart,pairT,chord_back hr,chord_back hs,chord_back ht,
      he.1,he.2.1,he.2.2] using! zero_scale w ((chord r * chord s * chord t)^3) h₀ ht hr hs hd

theorem reduce_one (h₀ : 0 < 1-t^2)
    (ht : t < 1) (hr : r < 1) (hs : s < 1) (hd : (√(1-t^2)*u)^2 = Δ t r s) (h : Bool) :
    numeratorOne (chord r) (chord s) (chord t) h +
      (√(1-t^2)*u) * oddPartOne (chord r) (chord s) (chord t) =
      (chord r * chord s * chord t)^3 * M₁ (data oneAt) t r s u h :=
  have he := clear_three (chord_pos hr) (chord_pos hs) (chord_pos ht)
  by simpa only [numeratorOne,oddPartOne,pairT,chord_back hr,chord_back hs,chord_back ht,
      he.1,he.2.1,he.2.2] using!
       one_scale (data oneAt) ((chord r * chord s * chord t)^3) h₀ ht hr hs hd h

end
end T17.Anchors.Local

