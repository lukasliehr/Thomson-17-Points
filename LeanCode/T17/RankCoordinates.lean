import T17.RankFraction
import T17.RankTransfer

/-!
# The affine sides of a normalized Gram cube
The argument ξ runs from zero to one. The Chebyshev argument is 2ξ - 1.
Every conversion between chord powers and ξ powers is checked by a
coefficient identity.
-/
noncomputable section
namespace T17.Rank
open Separation.Poly CAP.Bernstein

def chart (e : Bool) (x : ℝ) : Side := ⟨e, Bern.arg (span e) x⟩

theorem coord_chart (e : Bool) (x : ℝ) : (span e).coord (chart e x).t = x := by
  cases e <;> norm_num [span, chart, Bern.Span.coord, Bern.arg, Bern.width] <;> ring

theorem arg_chart (e : Bool) (x : ℝ) : (chart e x).normArg = 2*x-1 := by
  cases e <;> norm_num [span, chart, Side.normArg, Bern.arg, Bern.width] <;> ring

namespace Fraction
variable (x y z : ℝ)

def sideT (e : Bool) (u : Fraction) :=
  (lit (span e).l + lit (Bern.width (span e))*u).divBy 1000

theorem sideT_val (e : Bool) (u : Fraction) :
    val x y z (sideT e u) = (chart e (val x y z u)).t := by
  rw [sideT, divBy_val _ _ _ _ (by decide : 0 < 1000), add_val, mul_val, lit_val, lit_val]
  simp [chart,Bern.arg]

def equivTest (p q : Fraction) : Bool :=
  Separation.Poly.check ⟨24, 896, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1⟩ 0 0 (p-q).num

theorem equiv_sound {p q : Fraction} (h : equivTest p q = true) :
    val x y z p = val x y z q :=
  have hv : val x y z (p-q) = 0 := by
    simp only [val, check_sound h x y z, Nat.cast_zero, zero_mul, zero_div]
  sub_eq_zero.mp ((sub_val _ _ _ _ _).symm.trans hv)

def stretchOf (e : Bool) (v : List ℤ) (d : ℕ) :=
  (horner (lit 2 - lit 2 * sideT e (var 0)) v).divBy d

def native (a : List ℤ) (u : Fraction) := (horner u a).divBy (2^49)

theorem native_val (a : List ℤ) (u : Fraction) :
    val x y z (native a u) = Zonal.eval (val x y z u) a / 2^49 := by
  rw [native, divBy_val _ _ _ _ (by decide : 0 < 2^49), horner_val, Nat.cast_pow, Nat.cast_ofNat]

theorem stretch_eq {e : Bool} {v a : List ℤ} {d : ℕ} (hd : 0 < d)
    (h : equivTest (stretchOf e v d) (native a (var 0)) = true) (r : ℝ) :
    Zonal.eval (2 - 2*(chart e r).t) v / d = Zonal.eval r a / 2^49 := by
  have h1 := equiv_sound r 0 0 h
  simp only [stretchOf, divBy_val _ _ _ _ hd, native_val, horner_val, sub_val,
    mul_val, sideT_val, lit_val, var_val] at h1
  simpa using h1

end Fraction
end T17.Rank

