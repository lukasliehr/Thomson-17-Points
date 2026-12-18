import T17.MarkedZero
import T17.OrdinaryModel

/-! Marked C08 expressions in the same rational Kronecker language as
the ordinary comparison. -/
namespace T17.Anchors.MarkCode
noncomputable section
open T17.Inner.K T17.Anchors.Local T17.Anchors.PlainProof
open T17.Anchors.Squares T17.Labels.Many
variable {A : CAP.Wsos.Params}

def baseP (w : Witness) : E A :=
  divide (nat (Nat.sqrt (10^34 / (10000 - w.endpoint.natAbs^2)))) (10^15)

@[simp] theorem val_baseP (w : Witness) (x y z : ℝ) :
    (baseP w : E A).val x y z = base w := by
  simp only [baseP, val_divide _ _ (by decide : 0 < 10^15),val_nat,Nat.cast_pow,Nat.cast_ofNat,base]

def markerP (w : Witness) (b : Block) (m : ℕ) (l : Fin b.par.n) : E A :=
  if l.val + mode w b = 13 + m then power (baseP w) (mode w b) else nat 0

@[simp] theorem val_markerP (w : Witness) (b : Block) (m : ℕ) (l : Fin b.par.n) (x y z : ℝ) :
    (markerP w b m l : E A).val x y z = marker w b m l := by
  simp only [markerP,marker,apply_ite (fun a : E A => a.val x y z),
    val_power,val_baseP,val_nat,Nat.cast_zero]

def waveP (a d : E A) : ℕ → E A × E A
  | 0 => (nat 1,nat 0)
  | n+1 => let p := waveP a d n
           (a*p.1-d*p.2,p.1+a*p.2)

theorem val_wave (a d : E A) (x y z : ℝ) (n : ℕ) :
    ((waveP a d n).1.val x y z,(waveP a d n).2.val x y z) =
      wave (a.val x y z) (d.val x y z) n := by
  induction n with
  | zero => simp [waveP,wave]
  | succ n ih => simp only [waveP,wave,← ih,val_add,val_mul,val_sub]

def pairWith (w : Witness) (b : Block) (e : E A) (m : ℕ) : E A :=
  nat 2 * pairingP b (basisP w b e) (markerP w b m)

@[simp] theorem val_pairWith (w : Witness) (b : Block) (e : E A) (m : ℕ) (x y z : ℝ) :
    (pairWith w b e m).val x y z = J b (basisAt w b (e.val x y z)) (marker w b m) := by
  simp only [pairWith,val_mul,val_nat,Nat.cast_ofNat,val_pairingP,val_basisP,val_markerP,J,
    pairing_symm b (marker w b m) (basisAt w b (e.val x y z)),two_mul]

def projection (w : Witness) (b : Block) (t r s D : E A) : E A × E A :=
  let v := waveP (s-t*r) D (mode w b)
  (v.1*pairWith w b r 0,v.2*pairWith w b r 1)

@[simp] theorem val_re (w : Witness) (b : Block) (t r s D : E A) (x y z : ℝ) :
    (projection w b t r s D).1.val x y z =
    projRe w b (t.val x y z) (r.val x y z) (s.val x y z) (D.val x y z) := by
  have e := congrArg Prod.fst (val_wave (s-t*r) D x y z (mode w b))
  simpa only [projection,projRe,val_mul,val_pairWith,val_sub] using congrArg (· * J b (basisAt w b (r.val x y z)) (marker w b 0)) e

@[simp] theorem val_im (w : Witness) (b : Block) (t r s D : E A) (x y z : ℝ) :
    (projection w b t r s D).2.val x y z =
    projIm w b (t.val x y z) (r.val x y z) (s.val x y z) (D.val x y z) := by
  have e := congrArg Prod.snd (val_wave (s-t*r) D x y z (mode w b))
  simpa only [projection,projIm,val_mul,val_pairWith,val_sub] using congrArg (· * J b (basisAt w b (r.val x y z)) (marker w b 1)) e

def diagP (w : Witness) (b : Block) (t : E A) :=
  let q := power (nat 1 - power t 2) (mode w b)
  q * pairingP b (markerP w b 0) (markerP w b 0) +
  q * pairingP b (markerP w b 1) (markerP w b 1)

@[simp] theorem val_diagP (w : Witness) (b : Block) (t : E A) (x y z : ℝ) :
    (diagP w b t).val x y z = diagPart w b (t.val x y z) := by
  simp only [diagP,diagPart,val_add,val_sub,val_mul,val_nat,Nat.cast_one,val_pairingP,
    val_markerP,val_power]

end
end T17.Anchors.MarkCode
