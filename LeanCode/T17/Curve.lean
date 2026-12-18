import T17.CurveCheck

/-! Convert the structural Chebyshev approximations to exact inequalities
for the Coulomb kernel and its derivative. The error is charged separately. -/
noncomputable section
namespace T17.Curves
open Inner.K

structure Curve where
  lo : ℕ
  hi : ℕ
  prec : ℕ
  terms : List ℤ
  err : ℕ
  force : List ℤ

def intLit (n : ℤ) : F := dif n.toNat (-n).toNat

theorem intLit_val (n : ℤ) (x : ℝ) : (intLit n).val x 0 0 = (n:ℝ) :=
  (val_dif _ _ _ _ _).trans (by exact_mod_cast
    (show (n.toNat:ℤ) - (-n).toNat = n by omega))

def series (cs : List ℤ) (z : F) : F :=
  Inner.K.sum cs.length fun j => intLit (cs.getD j 0) * cheb z j

def seriesR (cs : List ℤ) (t : ℝ) : ℝ :=
  ∑ j : Fin cs.length, ((cs.getD j.val 0 : ℤ):ℝ)*CAP.Wsos.tV t j.val

theorem series_val (cs : List ℤ) (z : F) (x : ℝ) :
    (series cs z).val x 0 0 = seriesR cs (z.val x 0 0) := by
  simp only [series, val_sum, val_mul, val_cheb, intLit_val, seriesR]

namespace Curve
def arg (a : Curve) (t : ℝ) := (2000*(1+t) - a.lo - a.hi) / ((a.hi-a.lo:ℕ):ℝ)
def approx (a : Curve) (t : ℝ) := seriesR a.terms (a.arg t) / 2^a.prec
def linear (a : Curve) (t : ℝ) := seriesR a.force (a.arg t) / 2^(a.prec+1)
def loss (a : Curve) : ℝ := a.err / 2^a.prec

def prod : F := nat 1 - divide (X0*X0) 2
def z (a : Curve) : F :=
  divide (nat 2000 * (nat 1 + prod) - nat a.lo - nat a.hi) (a.hi-a.lo)

def payload (a : Curve) := divide (series a.terms a.z) (2^a.prec)
def weight (a : Curve) := divide (series a.force a.z) (2^(a.prec+1))
def fee (a : Curve) : F := divide (nat a.err) (2^a.prec)

def radial (a : Curve) : F :=
  nat 1 + (nat 1 + prod)*a.weight - X0 * (a.payload - a.fee)
def inverseLo (a : Curve) : F := nat 1 - power X0 3 * (a.payload - a.fee)
def inverseHi (a : Curve) : F := power X0 3 * (a.payload + a.fee) - nat 1

def verifiedRadial (a : Curve) (r : Row) : Bool :=
  Nat.blt a.lo a.hi && verify a.lo a.hi a.radial r
def verifiedInv (a : Curve) (l r : Row) : Bool :=
  Nat.blt a.lo a.hi && verify a.lo a.hi a.inverseLo l && verify a.lo a.hi a.inverseHi r

variable {a : Curve} {t : ℝ}

theorem prod_val {x : ℝ} (hx : x^2 = 2 - 2*t) : prod.val x 0 0 = t := by
  simp only [prod, val_sub, val_nat, val_divide _ _ (by decide : 0 < 2), val_mul,
    val_X0, Nat.cast_one, Nat.cast_ofNat]
  linarith only [hx]

theorem z_val {x : ℝ} (hu : a.lo < a.hi) (hx : x^2 = 2 - 2*t) :
    a.z.val x 0 0 = a.arg t := by
  simp only [z, val_divide _ _ (Nat.sub_pos_of_lt hu), val_sub, val_mul, val_add,
    val_nat, prod_val hx, Nat.cast_one, Nat.cast_ofNat, arg]

theorem payload_val {x : ℝ} (hu : a.lo < a.hi) (hx : x^2 = 2 - 2*t) :
    a.payload.val x 0 0 = a.approx t := by
  simp only [payload, val_divide _ _ (Nat.two_pow_pos a.prec), series_val,
    z_val hu hx, Nat.cast_pow, Nat.cast_ofNat, approx]

theorem weight_val {x : ℝ} (hu : a.lo < a.hi) (hx : x^2 = 2 - 2*t) :
    a.weight.val x 0 0 = a.linear t := by
  simp only [weight, val_divide _ _ (Nat.two_pow_pos (a.prec+1)), series_val,
    z_val hu hx, Nat.cast_pow, Nat.cast_ofNat, linear]

theorem fee_val (x : ℝ) : a.fee.val x 0 0 = a.loss := by
  simp only [fee, val_divide _ _ (Nat.two_pow_pos a.prec), val_nat,
    Nat.cast_pow, Nat.cast_ofNat, loss]


theorem radial_sound {r : Row} (h : verifiedRadial a r = true) {t : ℝ}
    (ht : Covers a.lo a.hi t) :
    a.approx t - a.loss ≤ (1 + (1+t)*a.linear t) * (Real.sqrt (2-2*t))⁻¹ :=
  let ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
  have hlt : a.lo < a.hi := Nat.blt_eq.mp hl
  have hs := sound hr ht
  have hx := Real.sq_sqrt (Real.sqrt_pos.mp hs.1).le
  have hp := hs.2
  by
    simp only [radial, val_add, val_sub, val_mul, val_nat, Nat.cast_one, prod_val hx,
      weight_val hlt hx, val_X0, payload_val hlt hx, fee_val] at hp
    exact ((le_div_iff₀ hs.1).mpr ((mul_comm _ _).trans_le (sub_nonneg.mp hp))).trans_eq
      (div_eq_mul_inv _ _)

theorem inverse_sound {l r : Row} (h : verifiedInv a l r = true) {t : ℝ}
    (ht : Covers a.lo a.hi t) :
    |a.approx t - (Real.sqrt (2-2*t))⁻¹^3| ≤ a.loss :=
  let ⟨hw,hr⟩ := Bool.and_eq_true_iff.mp h
  let ⟨hc,hl⟩ := Bool.and_eq_true_iff.mp hw
  have hlt : a.lo < a.hi := Nat.blt_eq.mp hc
  have hs := sound hl ht
  have hx := Real.sq_sqrt (Real.sqrt_pos.mp hs.1).le
  have hp := hs.2
  have hq := (sound hr ht).2
  by
    simp only [inverseLo, inverseHi, val_sub, val_add, val_mul, val_nat, Nat.cast_one,
      val_power, val_X0, payload_val hlt hx, fee_val] at hp hq
    exact
      have hpos := pow_pos hs.1 3
      have hu : (Real.sqrt (2-2*t))⁻¹^3 ≤ a.approx t + a.loss := by
        simpa only [one_div, inv_pow] using
          (div_le_iff₀ hpos).mpr ((sub_nonneg.mp hq).trans_eq (mul_comm _ _))
      have hlow : a.approx t - a.loss ≤ (Real.sqrt (2-2*t))⁻¹^3 := by
        simpa only [one_div, inv_pow] using
          (le_div_iff₀ hpos).mpr ((mul_comm _ _).trans_le (sub_nonneg.mp hp))
      abs_le.mpr ⟨by linarith only [hu], by linarith only [hlow]⟩

end Curve
end T17.Curves

