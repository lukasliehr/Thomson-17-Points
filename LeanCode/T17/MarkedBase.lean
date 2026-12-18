import T17.MarkedModel

/-! Rational formula for the polynomial part and the two normal signs. -/
namespace T17.Anchors.MarkCode
noncomputable section
open T17.Inner.K T17.Anchors.Local T17.Anchors.PlainProof
open T17.Labels.Many T17.Separation
variable {A : CAP.Wsos.Params}

def gainP (w : Witness) (t r s D : E A) :=
  let q := sumP w.blocks (fun b => (projection w b t t (nat 1) (nat 0)).1)
  let trace := sumP w.blocks (fun b => diagP w b t + diagP w b t)
  sumP w.blocks (fun b => (projection w b t r s D).1 + (projection w b t s r D).1) +
    divide (q + q - trace) 15

def normalP (w : Witness) (t r s D : E A) :=
  sumP w.blocks (fun b => (projection w b t r s D).2 + (projection w b t s r D).2)

@[simp] theorem val_gainP (w : Witness) (t r s D : E A) (x y z : ℝ) :
    (gainP w t r s D).val x y z =
      Local.gain w (t.val x y z) (r.val x y z) (s.val x y z) (D.val x y z) := by
  simp only [gainP,Local.gain,mainPart,polar,decay,val_add,val_sub,val_sumP,val_re,val_diagP,
    val_divide _ _ (by decide : 0 < 15),val_nat,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]

@[simp] theorem val_normalP (w : Witness) (t r s D : E A) (x y z : ℝ) :
    (normalP w t r s D).val x y z =
      normalPart w (t.val x y z) (r.val x y z) (s.val x y z) (D.val x y z) := by
  simp only [normalP,normalPart,val_sumP,val_add,val_im]

def detP (t r s : E A) :=
  nat 1 - power t 2 - power r 2 - power s 2 + nat 2*t*r*s

@[simp] theorem val_detP (t r s : E A) (x y z : ℝ) :
    (detP t r s).val x y z = Δ (t.val x y z) (r.val x y z) (s.val x y z) := by
  simp only [detP,Δ,val_add,val_sub,val_mul,val_nat,val_power,Nat.cast_one,Nat.cast_ofNat]

def dyad (k : ℤ) : E A := divide (intP k) (2^52)

@[simp] theorem val_dyad (k : ℤ) (x y z : ℝ) :
    (dyad k : E A).val x y z = (k:ℝ)/2^52 := by
  simp only [dyad,val_divide _ _ (by decide : 0 < 2^52),val_intP,Nat.cast_ofNat,Nat.cast_pow]

def mainP (w : Witness) (d i j k t r s : E A) :=
  polyP w d k i j t r s + d * (divide (nat 680 * dyad w.tau) 15 + gainP w t r s (detP t r s)) +
    dyad w.opening * ((s-t*r)*i+(r-t*s)*j+divide ((nat 1+t)*(nat 2-nat 2*t)*k) 15)

@[simp] theorem val_mainP (w : Witness) (d i j k t r s : E A) (x y z : ℝ) :
    (mainP w d i j k t r s).val x y z =
      Local.P w (d.val x y z) (i.val x y z) (j.val x y z) (k.val x y z)
        (t.val x y z) (r.val x y z) (s.val x y z) := by
  simp only [mainP,Local.P,τ,val_add,val_mul,val_sub,val_polyP,val_nat,val_dyad,
    val_gainP,val_detP,val_divide _ _ (by decide : 0 < 15),Nat.cast_ofNat,Nat.cast_one]

end
end T17.Anchors.MarkCode
