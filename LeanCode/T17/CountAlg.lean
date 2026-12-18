import T17.RankCoordinates
import T17.CountSumData

/-! Exact polynomial representation of the C06 slack on a typed triple. -/
noncomputable section
namespace T17.Counts.Code
open Rank Rank.Fraction Separation.Poly T17.Inner
open CAP.ThreePoint (evR QZ evR_X0 evR_X1 evR_X2)
variable (x y z : ℝ)

def integer (p : Expr) : Fraction := ⟨p, 1, Nat.zero_lt_one⟩

theorem integer_val (p : Expr) : val x y z (integer p) = p.value x y z := by
  simp [integer, val]

def circ (u v t : Fraction) : ℕ → Fraction
  | 0 => 1
  | 1 => t - u*v
  | n+2 => 2 * (t-u*v) * circ u v t (n+1) -
      (1-u*u) * (1-v*v) * circ u v t n

theorem circ_val (u v t : Fraction) :
    ∀ m, val x y z (circ u v t m) = Q m (val x y z u) (val x y z v) (val x y z t)
  | 0 => by simp [circ, one_val, Q, QZ]
  | 1 => by simp [circ, sub_val, mul_val, Q, QZ]
  | n+2 => by
    rw [circ]
    simp only [sub_val, mul_val, two_val, one_val, circ_val u v t (n+1), circ_val u v t n]
    simp only [Q, QZ, map_sub, map_mul, map_one, map_ofNat, map_pow, evR_X0, evR_X1, evR_X2, pow_two]

def sqr (v : Fraction) := v * v

theorem sqr_val (v : Fraction) :
    val x y z (sqr v) = val x y z v ^ 2 := by rw [sqr, mul_val, sq]

def natSum (n : ℕ) [NeZero n] (f : Fin n → Fraction) :=
  Fraction.total (fun i => f (Fin.ofNat n i)) n

theorem natSum_val (n : ℕ) [NeZero n] (f : Fin n → Fraction) :
    val x y z (natSum n f) = ∑ i, val x y z (f i) := by
  simp [natSum, total_val, Fin.ofNat, Nat.mod_eq_of_lt]

def zone (D : Data) (u : Fraction) : Fraction :=
  natSum 18 fun i =>
    let l := Zonal.leg i
    sqr ((lit ((D.Z.getD i.val 0:ℕ) : ℤ)).divBy (2^49)) *
      (horner u l.num).divBy l.denominator

theorem zone_val (D : Data) (u : Fraction) :
    val x y z (zone D u) = Zonal.total D.z (val x y z u) :=
  have hd : ∀ i, 0 < (Zonal.leg i).denominator := fun i =>
    Nat.cast_pos.mp (Zonal.Formula.certified.parts (Zonal.leg_ok i)).1
  by
    simp only [zone, natSum_val, mul_val, sqr_val, divBy_val _ _ _ _ (hd _),
      divBy_val _ _ _ _ (by decide : 0 < 2^49), horner_val, lit_val,
      Zonal.total, Data.z, Zonal.Formula.val, Nat.cast_pow, Nat.cast_ofNat, Int.cast_natCast]

structure Input where
  e : Bool
  i : Fin 3

def Input.point (d : Input) : Side := chart d.e (![x,y,z] d.i)
def Input.T (d : Input) : Fraction := sideT d.e (var d.i)
def Input.E (d : Input) : Expr := .lit 2 * .var d.i - .lit 1

theorem t_val (d : Input) : val x y z d.T = (d.point x y z).t := by
  simp only [Input.T, sideT_val, var_val, Input.point]

theorem e_val (d : Input) : d.E.value x y z = (d.point x y z).normArg := by
  simp only [Input.E, Zonal.sub_value, Expr.v_mul, Expr.v_lit, Expr.v_var, Input.point,
    arg_chart, Nat.cast_ofNat, Nat.cast_one]

end T17.Counts.Code

