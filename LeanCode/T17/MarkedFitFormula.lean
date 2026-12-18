import T17.MarkedFraction
import T17.MarkedFit

/-! The two polynomial parts of C08 in raw Gram variables. -/
noncomputable section
namespace T17.Anchors.MarkCode.Rat
open Rank (Fraction)
open Rank.Fraction PlainProof T17.Anchors.Local T17.Labels.Many
variable (x y z : ℝ)

theorem det_swap (x y z : ℝ) : Δ x z y = Δ x y z := by
  unfold Δ
  ring

def mainF (w : Witness) (t r s : Fraction) (m : Bool) :=
  F.list w.blocks (fun b => projectionF w b t r s m + projectionF w b t s r m)

theorem main_val (w : Witness) (t r s : Fraction) :
    val x y z (mainF w t r s false) =
      mainPart w (val x y z t) (val x y z r) (val x y z s) (Δ (val x y z t) (val x y z r) (val x y z s)) := by
  simp only [mainF,mainPart,F.list_val,projection_val,det_swap (val x y z t) (val x y z r) (val x y z s),add_val,Bool.false_eq_true,if_false]

theorem normal_val (w : Witness) (t r s : Fraction) :
    val x y z (mainF w t r s true) =
      normalPart w (val x y z t) (val x y z r) (val x y z s) (Δ (val x y z t) (val x y z r) (val x y z s)) := by
  simp only [mainF,normalPart,F.list_val,projection_val,det_swap (val x y z t) (val x y z r) (val x y z s),add_val,if_true]

def lowerF (f : Approximant) (w : Witness) (i j k : Band) (t r s : Fraction) :=
  F.read (f.lower i) t + F.read (f.lower j) r + F.read (f.lower k) s -
    (F.term f w j t r s + F.term f w i r t s +
     F.term f w k t s r + F.term f w i s t r +
     F.term f w k r s t + F.term f w j s r t) -
    F.debit w - (lit 2).divBy (10^10)

theorem lower_val (f : Approximant) (w : Witness) (i j k : Band) (t r s : Fraction) :
    val x y z (lowerF f w i j k t r s) =
      active f w i j k (val x y z t) (val x y z r) (val x y z s) := by
  simp only [lowerF,active,add_val,sub_val,F.read_val,F.term_val,F.debit_val,
    divBy_val _ _ _ _ (by decide : 0 < 10^10),lit_val,Int.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat]

def opF (t r s f g h : Fraction) :=
  (s-t*r)*f + (r-t*s)*g + ((1+t)*(2-2*t)*h).divBy 15

theorem op_val (t r s f g h : Fraction) :
    val x y z (opF t r s f g h) =
    openingAt (val x y z t) (val x y z r) (val x y z s) (val x y z f) (val x y z g) (val x y z h) := by
  simp only [opF,openingAt,add_val,sub_val,mul_val,one_val,two_val,
    divBy_val _ _ _ _ (by decide : 0 < 15),Nat.cast_ofNat]

def evenF (n : Fin 11) (i j k : Band) (t r s : Fraction) :=
  let w := endpointWitness n
  lowerF (approx n) w i j k t r s +
    ((lit 680*(lit w.tau).divBy (2^52)).divBy 15 +
      (mainF w t r s false + F.read (row n).low t)) +
    (lit w.opening).divBy (2^52) *
      opF t r s (F.read (slopeData j) r) (F.read (slopeData k) s) (F.read (slopeData i) t) -
    lit 10 * (lit 1).divBy (10^10)

theorem even_val (n : Fin 11) (i j k : Band) (t r s : Fraction) :
    val x y z (evenF n i j k t r s) = fitP n i j k (val x y z t) (val x y z r) (val x y z s) := by
  simp only [evenF,fitP,slope,eps,opVal,τ,sub_val,add_val,mul_val,lit_val,
    lower_val,main_val,F.read_val,op_val,divBy_val _ _ _ _ (by decide : 0 < 15),
    divBy_val _ _ _ _ (by decide : 0 < 10^10),divBy_val _ _ _ _ (by decide : 0 < 2^52),
    Int.cast_one,Int.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat]

def oddF (n : Fin 11) (j k : Band) (t r s : Fraction) :=
  let w := endpointWitness n
  mainF w t r s true + (lit w.normal).divBy (2^52) * baseF w *
    (F.read (slopeData j) r + F.read (slopeData k) s)

theorem odd_val (n : Fin 11) (j k : Band) (t r s : Fraction) :
    val x y z (oddF n j k t r s) = fitQ n j k (val x y z t) (val x y z r) (val x y z s) := by
  simp only [oddF,fitQ,slope,normalVal,normal_val,base_val,add_val,mul_val,F.read_val,
    lit_val,divBy_val _ _ _ _ (by decide : 0 < 2^52),Nat.cast_pow,Nat.cast_ofNat]

end T17.Anchors.MarkCode.Rat
