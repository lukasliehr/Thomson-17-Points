import T17.RankPoly
import T17.RankKernel

/-!
# Section 10, the shared pair polynomials
For edge indicator e, degree sum d and common-neighbor count c, the type
is 35e + 7(d-8) + c. A row lists the three groups of 10 coefficients
for non-edges, then the corresponding groups for edges. All coefficients
and table entries have the common denominator 2^49.
-/
noncomputable section
namespace T17.Rank
open CAP.Enum Finset
open T17.Packed (pairs)

structure Shares where
  raw : ℕ
  entries : ℕ
  base : ℤ
  tests : List Poly.Test

namespace Shares

def valid (v : ℕ) : Bool :=
  let e := v / 35
  let c := v % 7
  let d := v % 35 / 7 + 8
  Nat.ble c (6 - 4*e) && Nat.ble (2*(e+c)) d

def share (s : Shares) (e r k : ℕ) : ℤ := unpack s.raw 64 (30*e + 10*r + k)
def entry (s : Shares) (v : ℕ) : ℤ := unpack s.entries 64 v

def coeff (s : Shares) (v k : ℕ) : ℤ :=
  let e := v / 35
  let d : ℤ := (v % 35 / 7 + 8 : ℕ)
  let c : ℤ := (v % 7 : ℕ)
  Neg.neg ((15 - d + 2*e + c) * s.share e 0 k +
     (d - 2*e - 2*c) * s.share e 1 k + c * s.share e 2 k)

def price (s : Shares) (v : ℕ) (t : ℝ) : ℝ :=
  Poly.value (s.coeff v) (Poly.arg v t) / 2^49

def loss : ℤ := 1125900

def test (s : Shares) (v : ℕ) : Poly.Test := s.tests.getD v ⟨0,0,[]⟩

def good (s : Shares) : Bool :=
  allBelow (fun v => !valid v || (Poly.covers v (s.test v) &&
    Poly.ok (Poly.residual (s.coeff v) (s.entry v - loss)) (s.test v))) 70

theorem bound {s : Shares} (hs : s.good = true) {v : ℕ} (hv : v < 70) (hh : valid v = true)
    {t : ℝ} (hd : Poly.domain v t) :
    ((s.entry v : ℝ) - loss) / 2^49 ≤ s.price v t :=
  have hq := (allBelow_iff _ _).mp hs v hv
  have hc : Poly.covers v (s.test v) = true ∧
      Poly.ok (Poly.residual (s.coeff v) (s.entry v - loss)) (s.test v) = true := by
    simpa only [hh, Bool.not_true, Bool.false_or, Bool.and_eq_true] using! hq
  have hdom := Poly.covers_sound hc.1 hd
  have h := Poly.ok_sound hc.2 hdom.1 hdom.2
  have h1 := h.trans_eq (Poly.eval_residual (s.coeff v) (s.entry v - loss) (Poly.arg v t))
  div_le_div_of_nonneg_right (by simpa only [Int.cast_sub] using! sub_nonneg.mp h1)
    (by norm_num)

theorem coeff_identity (s : Shares) (v : ℕ) (t : ℝ) :
    let e := v / 35
    let d := ((v % 35 / 7 + 8 : ℕ) : ℝ)
    let c := ((v % 7 : ℕ) : ℝ)
    let f := fun r => Poly.value (s.share e r) (Poly.arg v t) / 2^49
    s.price v t = -((15 - d + 2*e + c)*f 0 + (d - 2*e - 2*c)*f 1 + c*f 2) := by
  simp only [price, coeff, Poly.value, Int.cast_neg, Int.cast_add, Int.cast_sub,
    Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, mul_div_assoc', mul_sum,
    ← sum_add_distrib, ← add_div, sum_neg_distrib, neg_div, add_mul, neg_mul, mul_assoc]


def legal (Y : Config) (v : Label → Label → ℕ) : Prop :=
  ∀ i j, i < j → v i j < 70 ∧ valid (v i j) = true ∧ Poly.domain (v i j) (G Y i j)

def tableSum (s : Shares) (v : Label → Label → ℕ) : ℤ :=
  s.base + pairs (fun i j => s.entry (v i j))

end Shares
end T17.Rank

