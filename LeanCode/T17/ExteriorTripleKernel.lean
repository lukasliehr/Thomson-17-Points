import T17.ExteriorNormalized
import T17.ExteriorBilinear
import T17.ExteriorSquares

/-! C14 trivariate checker. In the sorted showcase triple the coordinates
are the 01, 02 and 12 edges, in this order. -/
namespace T17.Exterior.TripleBox
noncomputable section
open T17.Inner.K T17.Exterior.Normalized T17.Exterior.Check

structure Witness where
  one : Block
  lo0 : Block
  hi0 : Block
  lo1 : Block
  hi1 : Block
  lo2 : Block
  hi2 : Block
  det : Block
  p : ℕ
  n : ℕ

def one : F := nat 1

def detP (u v t : F) :=
  one + nat 2 * u * v * t - u*u - v*v - t*t

def sides (a : F) (lo hi : Block) : F :=
  (one + a) * squares 4 (by decide) lo + (one - a) * squares 4 (by decide) hi

def weighted (w : Witness) (u v t : F) : F :=
  squares 5 le_rfl w.one +
  sides X0 w.lo0 w.hi0 + sides X1 w.lo1 w.hi1 + sides X2 w.lo2 w.hi2 +
  detP u v t * squares 3 (by decide) w.det

def singleShare (i j k : I) (a : F) :=
  T17.Inner.K.sum 11 fun n => fixed (CAP.slot 45 (Raw.shareRow i j k) n) * cheb a n

def shared (i j k : I) :=
  singleShare i j k X0 + singleShare i k j X1 + singleShare j k i X2

def roots (i j k : I) (u v t : F) :=
  Dot.twoRoots i j k X0 X1 u v t +
  Dot.twoRoots j i k X0 X2 u t v +
  Dot.twoRoots k i j X1 X2 v t u

def extra (i j k : I) (u v t : F) :=
  (mixedP i j k X0 v t + mixedP j i k X0 t v) +
  (mixedP i k j X1 u t + mixedP k i j X1 t u) +
  (mixedP j k i X2 u v + mixedP k j i X2 v u)

def base (i j k : I) : F := divide (dif (Raw.c i j k) (2^91)) (2^84)

def residual (w : Witness) (i j k : I) : F :=
  let u := axis (orbit i j) X0
  let v := axis (orbit i k) X1
  let t := axis (orbit j k) X2
  shared i j k + extra i j k u v t - roots i j k u v t - base i j k - weighted w u v t

def test (w : Witness) (i j k : I) : Bool := check (residual w i j k) w.p w.n

end
end T17.Exterior.TripleBox

