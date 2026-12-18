import T17.LabelsFast

/-! One common polynomial per endpoint and three six-entry tables of
corrections. Every cell uses the same monomial coefficients with only
the change of variables performed separately per box. -/
namespace T17.Anchors.PlainProof
open T17.Anchors.Local
open T17.Rank (Fraction)
open T17.Rank.Fraction Finset
noncomputable section
namespace F

def common (w : Witness) (u v t : Fraction) :=
  -(2*(roots w v u t + roots w t u v + roots w t v u)) - debit w -
  (lit 2).divBy (10^10)

def shape (w : Witness) (u v t : ℝ) :=
  -(2*(root w v u t + root w t u v + root w t v u)) -
   (bound w + τ w + 17*Rank.Zonal.mass (weights w)/680) - 2/10^10

theorem common_val (x y z : ℝ) (w : Witness) (u v t : Fraction) :
    val x y z (common w u v t) = shape w (val x y z u) (val x y z v) (val x y z t) := by
  simp only [common,shape,neg_val,add_val,mul_val,sub_val,two_val,roots_val,debit_val,
    divBy_val _ _ _ _ (by decide : 0 < 10^10),lit_val,Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_pow]

def raw (w : Witness) := common w (var 0) (var 1) (var 2)

theorem raw_val (x y z : ℝ) (w : Witness) : val x y z (raw w) = shape w x y z := by
  simp [raw,common_val,var_val]

def extra (f : Approximant) (w : Witness) (i : Band) (u v t : Fraction) :=
  read (f.lower i) u - read (f.slope i) u *
    (mult w v * (t-u*v) + mult w t * (v-u*t))

def a (f : Approximant) (w : Witness) (i : Band) := extra f w i (var 0) (var 1) (var 2)
def b (f : Approximant) (w : Witness) (i : Band) := extra f w i (var 1) (var 0) (var 2)
def c (f : Approximant) (w : Witness) (i : Band) := extra f w i (var 2) (var 0) (var 1)

theorem split_val (x y z : ℝ) (f : Approximant) (w : Witness) (i j k : Band) :
    active f w i j k x y z =
      val x y z (raw w) + val x y z (a f w i) + val x y z (b f w j) + val x y z (c f w k) := by
  simp only [active,adjusted,raw_val,shape,a,b,c,extra,sub_val,mul_val,add_val,read_val,
    mult_val,var_val, show ![x,y,z] 0 = x from rfl,show ![x,y,z] 1 = y from rfl,
    show ![x,y,z] 2 = z from rfl,root_swap w x y,root_swap w x z,root_swap w y z]
  ring

end F
end
end T17.Anchors.PlainProof

