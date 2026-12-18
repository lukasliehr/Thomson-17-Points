import T17.MarkedFitFormula
import T17.MarkedTarget

/-! All marked polynomial tests as rational expressions, on Gram
coordinates and with the common-neighbour flag resolved. -/
noncomputable section
namespace T17.Anchors.MarkCode.Rat
open Rank (Fraction)
open Rank.Fraction PlainProof T17.Anchors.Local
variable (x y z : ℝ)

def fee (w : Witness) (h : Bool) (t r s : Fraction) :=
  ((lit w.charge).divBy (2^52) + (lit 82).divBy 1000 * (t - (lit 1).divBy 4)) *
    ((if h then 1 else 0) - (lit 1).divBy 15) +
  (lit w.mult).divBy (2^52) * ((if h then (lit 1422).divBy 1000 - r - s else 0) +
    (t+(lit 1172).divBy 1000 - (lit 1422).divBy 1000).divBy 15)

theorem fee_val (w : Witness) (h : Bool) (t r s : Fraction) :
    val x y z (fee w h t r s) = pay w h (val x y z t) (val x y z r) (val x y z s) := by
  simp only [fee,pay,add_val,mul_val,sub_val,apply_ite (val x y z),one_val,zero_val,
    divBy_val _ _ _ _ (by decide : 0 < 2^52),divBy_val _ _ _ _ (by decide : 0 < 1000),
    divBy_val _ _ _ _ (by decide : 0 < 4),divBy_val _ _ _ _ (by decide : 0 < 15),
    lit_val,Int.cast_natCast,Int.cast_one,Int.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat,
    show (82:ℝ)/1000 = 0.082 by norm_num, show (1422:ℝ)/1000 = 1.422 by norm_num,
    show (1172:ℝ)/1000 = 1.172 by norm_num]

def ratioA (d : Fraction) :=
  let a := (lit 36).divBy 100
  let b := (lit 45).divBy 100
  (d+b*b)*(2*a) + 2*b*(d+a*a)

def ratioB (d : Fraction) :=
  let a := (lit 36).divBy 100
  let b := (lit 45).divBy 100
  (d+b*b)*(d+a*a) + 2*b*d*(2*a)

theorem ratios (d : Fraction) :
    val x y z (ratioA d) = lowA (val x y z d) ∧ val x y z (ratioB d) = lowB (val x y z d) := by
  simp only [ratioA,ratioB,lowA,lowB,sq,add_val,mul_val,two_val,divBy_val _ _ _ _ (by decide : 0 < 100),
    lit_val,Int.cast_ofNat,Nat.cast_ofNat,and_self]

def formula (i : Case) (j k : Band) (e : Bool) (t r s : Fraction) :=
  let a := evenF (firstID i) (anchor i) j k t r s
  let b := evenF (nextID i) (anchor i) j k t r s
  let p := a + fee (endpointWitness (firstID i)) (unique i) t r s
  let q := oddF (firstID i) j k t r s
  let d := detF t r s
  if small i then ((lit (highT i)).divBy 1000-t)*a + (t-(lit (lowT i)).divBy 1000)*b
  else if unique i then (if e then p*ratioB d + q*d*ratioA d else p+q)
  else if e then p*p-q*q*d else p

theorem formula_val (i : Case) (j k : Band) (e : Bool) (t r s : Fraction) :
    val x y z (formula i j k e t r s) =
      test i j k e (val x y z t) (val x y z r) (val x y z s) := by
  simp only [formula,test,blend,markedValue,apply_ite (val x y z),add_val,sub_val,mul_val,
    even_val,odd_val,fee_val,(ratios _ _ _ _).1,(ratios _ _ _ _).2,det_val,
    divBy_val _ _ _ _ (by decide : 0 < 1000),lit_val,Nat.cast_ofNat]

end T17.Anchors.MarkCode.Rat
