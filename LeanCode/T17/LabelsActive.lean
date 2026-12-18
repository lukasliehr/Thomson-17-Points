import T17.LabelsFraction

/-! The ordinary C08 fit on one ordered triple of bands. -/
namespace T17.Anchors.PlainProof
open T17.Rank (Fraction)
open T17.Rank.Fraction
open T17.Separation.Poly
open T17.Labels CAP.Bernstein
noncomputable section
namespace F

variable (x y z : ℝ)

def band (i : Band) (m : Fin 3) :=
  (lit (endpoint i.castSucc) + lit (endpoint i.succ - endpoint i.castSucc) * var m).divBy (10^10)

theorem band_val (i : Band) (m : Fin 3) :
    val x y z (band i m) = axis i (![x,y,z] m) := by
  simp only [band,axis,left,right,divBy_val _ _ _ _ (by decide : 0 < 10^10),
    add_val,mul_val,lit_val,var_val,Int.cast_sub,Nat.cast_pow,Nat.cast_ofNat]
  ring

def formula (f : Approximant) (w : Witness) (i j k : Band) :=
  let u := band i 0
  let v := band j 1
  let t := band k 2
  read (f.lower i) u + read (f.lower j) v + read (f.lower k) t -
    (term f w j u v t + term f w i v u t +
     term f w k u t v + term f w i t u v +
     term f w k v t u + term f w j t v u) -
    debit w - (lit 2).divBy (10^10)

theorem formula_val (f : Approximant) (w : Witness) (i j k : Band) :
    val x y z (formula f w i j k) = active f w i j k (axis i x) (axis j y) (axis k z) := by
  simp only [formula,active,add_val,sub_val,read_val,term_val,debit_val,band_val,
    divBy_val _ _ _ _ (by decide : 0 < 10^10),lit_val,Nat.cast_pow,Nat.cast_ofNat,Int.cast_ofNat]
  rfl

def determinant (i j k : Band) :=
  let u := band i 0
  let v := band j 1
  let t := band k 2
  (-(1 - u*u - v*v - t*t + 2*u*v*t))

theorem determinant_val (i j k : Band) :
    val x y z (determinant i j k) = -Many.Δ (axis i x) (axis j y) (axis k z) := by
  simp only [determinant,Many.Δ,add_val,sub_val,mul_val,neg_val,one_val,two_val,band_val,sq]
  rfl

def markedPass (P : Params) (data : ℕ) (f : Fraction) :=
  Floor.passes P data f.den 1536 12 (Expr.lit (2^68) * f.num)

theorem lower {P : Params} {data : ℕ} {f : Fraction}
    (h : markedPass P data f = true) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    pEval P data x y z ≤ (2:ℝ)^68 * val x y z f :=
  have hf : (f.den:ℝ) * pEval P data x y z ≤ (2:ℝ)^68 * f.num.value x y z := by
    simpa only [Expr.v_mul,Expr.v_lit,Nat.cast_pow,Nat.cast_ofNat]
      using Floor.sound (e := Expr.lit (2^68) * f.num) (W := 1536) (k := 12) h hx hy hz
  have hd : 0 < (f.den:ℝ) := Nat.cast_pos.mpr f.pos
  by rw [val, ← mul_div_assoc, le_div_iff₀ hd, mul_comm]
     exact hf

end F

def activePass (f : Approximant) (w : Witness) (i j k : Band) (P : Params) (data : ℕ) :=
  F.markedPass P data (F.formula f w i j k)

def guardPass (i j k : Band) (P : Params) (data : ℕ) :=
  F.markedPass P data (F.determinant i j k)

theorem activeSign (f : Approximant) (w : Witness) (i j k : Band)
    (P : Params) (X Y : ℕ) (ha : activePass f w i j k P X = true)
    (hg : guardPass i j k P Y = true) (hs : Floor.Safe P X Y) : ActiveSign f w i j k :=
  fun x y z hx hy hz hd =>
    have hY := F.lower x y z (f := F.determinant i j k) hg hx.1 hy.1 hz.1
    have hX := F.lower x y z (f := F.formula f w i j k) ha hx.1 hy.1 hz.1
    have h0 : pEval P Y x y z ≤ 0 :=
      hY.trans ((congrArg ((2:ℝ)^68 * ·) (F.determinant_val x y z i j k)).le.trans
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (neg_nonpos.mpr hd)))
    (nonneg_of_mul_nonneg_right ((hs x y z hx hy hz h0).trans hX) (by norm_num)).trans_eq
      (F.formula_val x y z f w i j k)

end
end T17.Anchors.PlainProof

