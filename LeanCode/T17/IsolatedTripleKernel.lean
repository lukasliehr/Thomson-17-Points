import T17.IsolatedNormalized
import T17.IsolatedBilinear
import T17.IsolatedSquares
import T17.InnerTripleSound

/-! C15 trivariate checker. In the sorted paper triple the coordinates
are the 01, 02 and 12 edges, in this order. -/
namespace T17.Isolated.TripleBox
noncomputable section
open T17.Inner.K T17.Isolated.Normalized T17.Isolated.Check

open T17.Inner.TripleBox (X1 X2 bonus)
abbrev Witness := T17.Inner.TripleBox.Witness

def singleShare (i j k : I) (a : F) :=
  T17.Inner.K.sum 9 fun n => fixed (CAP.slot 45 (Raw.shareRow i j k) n) * cheb a n

def shared (i j k : I) :=
  singleShare i j k X0 + singleShare i k j X1 + singleShare j k i X2

def roots (i j k : I) (u v t : F) :=
  Dot.twoRoots i j k X0 X1 u v t +
  Dot.twoRoots j i k X0 X2 u t v +
  Dot.twoRoots k i j X1 X2 v t u

def base (i j k : I) : F := divide (dif (Raw.c i j k) (2^91)) (2^80)

def residual (w : Witness) (i j k : I) : F :=
  let u := axis (cell i j) X0
  let v := axis (cell i k) X1
  let t := axis (cell j k) X2
  shared i j k - roots i j k u v t - base i j k - bonus w u v t

def test (w : Witness) (i j k : I) : Bool := check (residual w i j k) w.p w.n

end
end T17.Isolated.TripleBox

