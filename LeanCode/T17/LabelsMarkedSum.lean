import T17.LabelsMarkedDefs
import T17.LabelsPieces

/-! Decompose the two marked anchored polynomials into fixed and radial
components. Matrix products only need to be evaluated once per endpoint. -/
namespace T17.Anchors.MarkCode
open T17.Anchors.PlainProof
open T17.Rank (Fraction)
open T17.Rank.Fraction
noncomputable section

def X : Fraction := var 0
def Y : Fraction := var 1
def Z : Fraction := var 2

def initial (n : Fin 11) :=
  let w := endpointWitness n
  let b := markAxis n
  F.extra (approx n) w b Z X Y +
    ((lit 680*(lit w.tau).divBy (2^52)).divBy 15 +
      (Rat.mainF w Z X Y false + F.read (row n).low Z)) +
    (lit w.opening).divBy (2^52) * (((1+Z)*(2-2*Z)*F.read (slopeData b) Z).divBy 15) -
    lit 10 * (lit 1).divBy (10^10)

def offset (n : Fin 11) (b : Band) (r s : Fraction) :=
  let w := endpointWitness n
  F.extra (approx n) w b r s Z +
    (lit w.opening).divBy (2^52) * ((s-Z*r) * F.read (slopeData b) r)

def offsetQ (j : Band) (r : Fraction) :=
  let w := endpointWitness 10
  (lit w.normal).divBy (2^52) * Rat.baseF w * F.read (slopeData j) r

def qcore := Rat.mainF (endpointWitness 10) Z X Y true

theorem cycle (f : Approximant) (w : Witness) (i j k : Band) (r s t : ℝ) :
    active f w i j k t r s = active f w j k i r s t := by
  unfold active
  ring

theorem four (n : Fin 11) (j k : Band) (r s t : ℝ) :
    fitP n (markAxis n) j k t r s =
    val r s t (F.raw (endpointWitness n)) + val r s t (initial n) +
    val r s t (offset n j X Y) + val r s t (offset n k Y X) := by
  rw [fitP,cycle,F.split_val]
  simp only [F.a,F.b,F.c,initial,offset,X,Y,Z,τ,slope,opVal,openingAt,eps,mul_val,add_val,sub_val,
    Rat.main_val,F.read_val,lit_val,var_val,one_val,two_val,Nat.cast_pow,Nat.cast_ofNat,
    Int.cast_one,Int.cast_ofNat,divBy_val _ _ _ _ (by decide : 0 < 15),
    divBy_val _ _ _ _ (by decide : 0 < 2^52),divBy_val _ _ _ _ (by decide : 0 < 10^10),
    show ![r,s,t] 0 = r from rfl,show ![r,s,t] 1 = s from rfl,show ![r,s,t] 2 = t from rfl]
  ring

theorem three (j k : Band) (r s t : ℝ) :
    fitQ 10 j k t r s = val r s t qcore +
      val r s t (offsetQ j X) + val r s t (offsetQ k Y) := by
  simp only [qcore,offsetQ,fitQ,slope,normalVal,Rat.normal_val,Rat.base_val,
    mul_val,F.read_val,divBy_val _ _ _ _ (by decide : 0 < 2^52),
    lit_val,Nat.cast_pow,Nat.cast_ofNat,X,Y,Z,var_val,show ![r,s,t] 0 = r from rfl,
    show ![r,s,t] 1 = s from rfl,show ![r,s,t] 2 = t from rfl]
  ring

end
end T17.Anchors.MarkCode

