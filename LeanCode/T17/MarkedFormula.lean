import T17.MarkedBase

namespace T17.Anchors.MarkCode
noncomputable section
open T17.Inner.K T17.Anchors.Local T17.Anchors.PlainProof T17.Separation
variable {A : CAP.Wsos.Params}

def uniqueP (w : Witness) (d i j k t r s : E A) (h : Bool) :=
  mainP w d i j k t r s + d * (
    (dyad w.charge + divide (nat 82) 1000*(t-divide (nat 1) 4)) *
      ((if h then nat 1 else nat 0) - divide (nat 1) 15) +
    dyad w.mult * ((if h then divide (nat 1422) 1000-r-s else nat 0) +
      divide (t+divide (nat 1172) 1000-divide (nat 1422) 1000) 15))

@[simp] theorem val_uniqueP (w : Witness) (d i j k t r s : E A) (h : Bool) (x y z : ℝ) :
    (uniqueP w d i j k t r s h).val x y z =
      P₁ w (d.val x y z) (i.val x y z) (j.val x y z) (k.val x y z)
        (t.val x y z) (r.val x y z) (s.val x y z) h := by
  simp only [uniqueP,P₁,val_mainP,val_add,val_sub,val_mul,val_nat,val_dyad,
    val_divide _ _ (by decide : 0 < 1000), val_divide _ _ (by decide : 0 < 4),
    val_divide _ _ (by decide : 0 < 15), apply_ite (fun a : E A => a.val x y z),
    Int.cast_natCast,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    show (82:ℝ)/1000 = 0.082 by norm_num, show (1422:ℝ)/1000 = 1.422 by norm_num,
    show (1172:ℝ)/1000 = 1.172 by norm_num]

def oddP (w : Witness) (d i j t r s : E A) :=
  d * normalP w t r s (detP t r s) + dyad w.normal * baseP w * (i+j)

@[simp] theorem val_oddP (w : Witness) (d i j t r s : E A) (x y z : ℝ) :
    (oddP w d i j t r s).val x y z =
      R₁ w (d.val x y z) (i.val x y z) (j.val x y z)
        (t.val x y z) (r.val x y z) (s.val x y z) := by
  simp only [oddP,R₁,Local.R,val_normalP,val_add,val_mul,val_detP,val_dyad,val_baseP]

def zero (w : Witness) (a b c : E A) :=
  mainP w (power (a*b*c) 3) (power (b*c) 3) (power (a*c) 3) (power (a*b) 3)
    (productP c) (productP a) (productP b)

def marked (w : Witness) (a b c : E A) (h : Bool) :=
  uniqueP w (power (a*b*c) 3) (power (b*c) 3) (power (a*c) 3) (power (a*b) 3)
    (productP c) (productP a) (productP b) h

def odd (w : Witness) (a b c : E A) :=
  oddP w (power (a*b*c) 3) (power (b*c) 3) (power (a*c) 3)
    (productP c) (productP a) (productP b)

@[simp] theorem val_zero (w : Witness) (a b c : E A) (x y z : ℝ) :
    (zero w a b c).val x y z = numerator w (a.val x y z) (b.val x y z) (c.val x y z) := by
  simp only [zero,numerator,val_mainP,val_power,val_mul,val_productP,pairT]

@[simp] theorem val_marked (a b c : E A) (h : Bool) (x y z : ℝ) :
    (marked (data oneAt) a b c h).val x y z =
      numeratorOne (a.val x y z) (b.val x y z) (c.val x y z) h := by
  simp only [marked,numeratorOne,val_uniqueP,val_power,val_mul,val_productP,pairT]

@[simp] theorem val_odd (a b c : E A) (x y z : ℝ) :
    (odd (data oneAt) a b c).val x y z = oddPartOne (a.val x y z) (b.val x y z) (c.val x y z) := by
  simp only [odd,oddPartOne,val_oddP,val_power,val_mul,val_productP,pairT]

end
end T17.Anchors.MarkCode
