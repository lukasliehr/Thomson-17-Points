import T17.RankScheme
import T17.Curve
import T17.CountCoefficients
import T17.Degrees

/-! Real statement of the two contact-count certificates in §6.
All scalar fields of Data and every table entry retain the original
integer scale. A column is a list of Chebyshev coefficients. -/
noncomputable section
namespace T17.Counts
open Rank T17.Inner

abbrev Columns := List (List ℤ)
abbrev Split := Columns × Columns

def coeffs (P : Split) (e : Bool) (n : ℕ) : List ℤ :=
  (if e then P.2 else P.1).getD n []

def col (P : Split) (n : ℕ) (x : Side) : ℝ :=
  Curves.seriesR (coeffs P x.e n) x.normArg / 2^49

def sos (P : Split) (x : Side) : ℝ := ∑ n : Fin 13, col P n.val x ^ 2

theorem sos_nonneg (P : Split) (x : Side) : 0 ≤ sos P x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

structure Data where
  c : ℝ
  a : ℝ
  b : ℝ
  g : ℝ
  d : ℝ
  Z : List ℕ
  l₀ : ℝ
  l₁ : ℝ
  l₂ : ℝ
  l₃ : ℝ
  rad : Bool → Curves.Curve
  inv : Bool → Curves.Curve
  roots : List Split
  lowF : Split
  highF : Split
  commonF : Split

def bit (x : Side) : ℝ := x.e.toNat
def nEdge (x y w : Side) : ℕ := x.e.toNat + y.e.toNat + w.e.toNat
def edgeSum (x y w : Side) : ℝ := bit x + bit y + bit w
def wedgeSum (x y w : Side) : ℝ := bit x*bit y + bit x*bit w + bit y*bit w
def triSum (x y w : Side) : ℝ := bit x*bit y*bit w

namespace Data

variable (D : Data)

def z : Zonal.Weights := fun i => ((D.Z.getD i.val 0 : ℕ) : ℝ) / 2^49
def amp (m : Fin 13) (r : Fin 18) (x : Side) : ℝ :=
  col (D.roots.getD m.val ([],[])) r.val x

def lo := sos D.lowF
def hi := sos D.highF
def common := sos D.commonF

def kernel (x y w : Side) : ℝ :=
  ∑ m, ∑ r, D.amp m r x * D.amp m r y * Q m x.t y.t w.t

def pair (x : Side) : ℝ :=
  (D.rad x.e).approx x.t - (D.rad x.e).loss -
    2 * D.kernel x x ⟨false,1⟩ - 2 * Zonal.total D.z x.t

def bound (e : Bool) : ℝ :=
  (((D.rad e).force.map Int.natAbs).sum : ℕ) / (2:ℝ)^((D.rad e).prec+1)

def correction (x y w : Side) : ℝ :=
  (w.t - x.t*y.t) * (D.rad x.e).linear x.t * (D.inv y.e).approx y.t -
    D.bound x.e * (D.inv y.e).loss

def term (x y w : Side) : ℝ := D.kernel x y w - D.correction x y w

def mixed (x y w : Side) : ℝ :=
  D.term x y w + D.term y x w + D.term x w y + D.term w x y + D.term y w x + D.term w y x

def tax (x y w : Side) : ℝ :=
  (2*(bit x-4)/15 + bit y + bit w) * D.lo x +
  (2*(6-bit x)/15 - bit y - bit w) * D.hi x +
  (2/15 - bit y*bit w) * bit x * D.common x

def affine (x y w : Side) : ℝ :=
  (D.a*edgeSum x y w/15 + D.b*triSum x y w + D.g*wedgeSum x y w + D.d/680) / 2^49

def loss (n : ℕ) : ℝ :=
  (if n = 0 then D.l₀ else if n = 1 then D.l₁ else if n = 2 then D.l₂ else D.l₃) / 10^9

def credit (x y w : Side) : ℝ :=
  D.affine x y w + D.loss (nEdge x y w) -
    (D.tax x y w + D.tax y x w + D.tax w x y)

def slack (x y w : Side) : ℝ :=
  -D.c/2^49 + (D.pair x + D.pair y + D.pair w)/15 + D.credit x y w - D.mixed x y w

def Checked : Prop :=
  ∀ x y w : Side, x.allowed → y.allowed → w.allowed →
    0 ≤ 1 + 2*x.t*y.t*w.t - x.t^2 - y.t^2 - w.t^2 → 0 ≤ D.slack x y w

def result (E m T W : ℝ) : Prop :=
  resummed E m T W D.c D.a D.b D.g D.d D.Z D.l₀ D.l₁ D.l₂ D.l₃

end Data
end T17.Counts
