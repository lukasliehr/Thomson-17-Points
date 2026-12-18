import T17.MarkedFormula
import T17.LabelsFraction

/-! Marked root rows in the rational expression grammar used by the
unit-cube polynomial checker. -/
noncomputable section
namespace T17.Anchors.MarkCode.Rat
open Rank (Fraction)
open Rank.Fraction PlainProof T17.Anchors.Local

variable (x y z : ℝ)

def baseF (w : Witness) := (lit (Nat.sqrt (10^34 / (10000 - w.endpoint.natAbs^2)))).divBy (10^15)

theorem base_val (w : Witness) : val x y z (baseF w) = base w := by
  simp only [baseF,base,divBy_val _ _ _ _ (by decide : 0 < 10^15),lit_val,
    Int.cast_natCast,Nat.cast_pow,Nat.cast_ofNat]

def powerF (u : Fraction) : ℕ → Fraction
  | 0 => 1
  | n+1 => powerF u n * u

theorem power_val (u : Fraction) : ∀ n, val x y z (powerF u n) = val x y z u ^ n
  | 0 => by rw [powerF,one_val,pow_zero]
  | n+1 => by rw [powerF,mul_val,power_val u n,pow_succ]

def markerF (w : Witness) (b : Block) (m : ℕ) (l : Fin b.par.n) :=
  if l.val + mode w b = 13+m then powerF (baseF w) (mode w b) else 0

theorem marker_val (w : Witness) (b : Block) (m : ℕ) (l : Fin b.par.n) :
    val x y z (markerF w b m l) = marker w b m l := by
  simp only [markerF,marker,apply_ite (val x y z),power_val,base_val,zero_val]

def waveF (a D : Fraction) : ℕ → Fraction × Fraction
  | 0 => (1,0)
  | 1 => (a,1)
  | n+2 => let p := waveF a D (n+1)
           (a*p.1-D*p.2,p.1+a*p.2)

theorem wave_val (a D : Fraction) : ∀ n,
    (val x y z (waveF a D n).1,val x y z (waveF a D n).2) = wave (val x y z a) (val x y z D) n
  | 0 => by simp [waveF,wave,zero_val,one_val]
  | 1 => by simp [waveF,wave,one_val]
  | n+2 => by
    rw [waveF,wave,← wave_val a D (n+1)]
    simp only [add_val,mul_val,sub_val]

def detF (t r s : Fraction) := 1-t*t-r*r-s*s+2*t*r*s

theorem det_val (t r s : Fraction) :
    val x y z (detF t r s) = Labels.Many.Δ (val x y z t) (val x y z r) (val x y z s) := by
  simp only [detF,Labels.Many.Δ,add_val,mul_val,sub_val,one_val,two_val,sq]

def projectionF (w : Witness) (b : Block) (t r s : Fraction) (m : Bool) :=
  let a := waveF (s-t*r) (detF t r s) (mode w b)
  (if m then a.2 else a.1) * (2*F.pair b (F.basis w b r) (markerF w b m.toNat))

theorem projection_val (w : Witness) (b : Block) (t r s : Fraction) (m : Bool) :
    val x y z (projectionF w b t r s m) =
      let t' := val x y z t
      let r' := val x y z r
      let s' := val x y z s
      let d := Labels.Many.Δ t' r' s'
      if m then projIm w b t' r' s' d else projRe w b t' r' s' d := by
  have hw := wave_val x y z (s-t*r) (detF t r s) (mode w b)
  simp only [det_val,sub_val,mul_val] at hw
  cases m <;> simp only [projectionF,projRe,projIm,← hw,F.pair_val,F.basis_val,marker_val,
    Bool.false_eq_true,if_false,if_true,Bool.toNat_false,Bool.toNat_true,mul_val,two_val]
  all_goals simp only [J,pairing_symm b (marker w b _) (basisAt w b _),two_mul]

end T17.Anchors.MarkCode.Rat
