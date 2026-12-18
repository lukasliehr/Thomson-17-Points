import T17.MarkedWAtom
import T17.MarkedShift

/-! Combine the labelled even and odd polynomial tables for the
four marked tests. Kronecker layouts have room for every exponent
arising from interpolation, multiplication by a determinant or
squaring the marked value. -/
namespace T17.Anchors.MarkCode.Expand
noncomputable section
open T17.Anchors.PlainProof
open CAP.Bernstein
open T17.Rank.Fraction

structure Tables where
  a : ℕ
  b : ℕ
  c : ℕ
  ha : dataOk markProto a = true
  hb : dataOk markProto b = true
  hc : dataOk oddProto c = true

structure Correct (d : Tables) (i : Case) (j k : Band) : Prop where
  ha : ∀ r s t, pEval markProto d.a r s t =
    markUnit * fitP (firstID i) (anchor i) j k t r s
  hb : ∀ r s t, pEval markProto d.b r s t =
    markUnit * fitP (nextID i) (anchor i) j k t r s
  hc : ∀ r s t, pEval oddProto d.c r s t = markUnit * fitQ 10 j k t r s

theorem unit_pos : 0 < markUnit := by decide +kernel

variable {w q : ℕ}

def even (x : ℕ) (hd : dataOk markProto x = true) (hw : 2048 ≤ w) (hq : 15 ≤ q) :
    Code w q :=
  ⟨Atom.table x hd (by decide) hq hw (by decide),markUnit,unit_pos⟩

def odd (x : ℕ) (hd : dataOk oddProto x = true) (hw : 2048 ≤ w) (hq : 15 ≤ q) :
    Code w q :=
  ⟨Atom.table x hd (by decide) ((by decide : 14 ≤ 15).trans hq) hw (by decide),markUnit,unit_pos⟩

theorem even_eq (x : ℕ) (hd : dataOk markProto x = true) (hw : 2048 ≤ w) (hq : 15 ≤ q)
    (r s t : ℝ) :
    (even x hd hw hq).value r s t = pEval markProto x r s t / markUnit :=
  congrArg (· / (markUnit:ℝ)) (raw_value markProto x r s t)

theorem odd_eq (x : ℕ) (hd : dataOk oddProto x = true) (hw : 2048 ≤ w) (hq : 15 ≤ q)
    (r s t : ℝ) :
    (odd x hd hw hq).value r s t = pEval oddProto x r s t / markUnit :=
  congrArg (· / (markUnit:ℝ)) (raw_value oddProto x r s t)

def combine (i : Case) (e : Bool) (d : Tables) (hw : 2048 ≤ w) (hq : 15 ≤ q) :
    Code w q :=
  let r := var 0
  let s := var 1
  let t := var 2
  let a := even d.a d.ha hw hq
  let b := even d.b d.hb hw hq
  let p := a + Code.fromExpr (Rat.fee (endpointWitness (firstID i)) (unique i) t r s)
  let u := odd d.c d.hc hw hq
  let z := Rat.detF t r s
  if small i then Code.fromExpr ((lit (highT i)).divBy 1000 - t) * a +
      Code.fromExpr (t - (lit (lowT i)).divBy 1000) * b
  else if unique i then (if e then p * Code.fromExpr (Rat.ratioB z) +
      u * Code.fromExpr (z * Rat.ratioA z) else p+u)
  else if e then p*p - u*u*Code.fromExpr z else p

theorem combine_value {i : Case} {j k : Band} {d : Tables} (h : Correct d i j k)
    (e : Bool) (hw : 2048 ≤ w) (hq : 15 ≤ q) (r s t : ℝ) :
    (combine i e d hw hq).value r s t = test i j k e t r s :=
  have hf : small i = false → firstID i = 10 :=
    (by decide +kernel : ∀ i : Case, small i = false → firstID i = 10) i
  have hz : (markUnit : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr unit_pos.ne'
  by
    simp only [combine, test, blend, markedValue, apply_ite (fun a : Code w q => a.value r s t),
      Code.value_add, Code.value_mul, Code.value_sub, Code.value_fromExpr,
      even_eq, odd_eq, h.ha, h.hb, h.hc, mul_div_cancel_left₀ _ hz,
      Rat.fee_val, (Rat.ratios r s t _).1, (Rat.ratios r s t _).2, Rat.det_val,
      var_val, sub_val, mul_val, divBy_val _ _ _ _ (by decide : 0 < 1000),
      lit_val, Nat.cast_ofNat, show ![r,s,t] 0 = r from rfl, show ![r,s,t] 1 = s from rfl,
      show ![r,s,t] 2 = t from rfl]
    by_cases hs : small i = true
    · rw [if_pos hs, if_pos hs]
    · simp only [if_neg hs, hf (Bool.eq_false_iff.mpr hs), mul_assoc]

def width (n : ℕ) : ℕ := if n ≤ 18 then 3328 else 5504
def height (n : ℕ) : ℕ := if n ≤ 18 then 1152 else 2240

theorem width_ok (n : ℕ) : 2048 ≤ width n := by unfold width; split <;> decide

def accepts (d : Tables) (c : Certificate) (i : Case) (j k : Band) (e : Bool) : Bool :=
  if hq : 15 ≤ c.degree+1 then
    let a := combine i e d (width_ok c.degree) hq
    let P := wideBox i j k c.degree (width c.degree) (height c.degree)
    Code.exact P a &&
    shifted i j k (width c.degree) (height c.degree) (a.den/2^74) (Code.data P a) c
  else false

theorem apply_mark {d : Tables} {c : Certificate} {i : Case} {j k : Band} {e : Bool}
    (hd : Correct d i j k) (hc : accepts d c i j k e = true)
    (hs : Labels.Floor.Safe c.box c.x c.y) : InCube i j k e :=
  if hq : 15 ≤ c.degree+1 then
    let a := combine i e d (width_ok c.degree) hq
    let P := wideBox i j k c.degree (width c.degree) (height c.degree)
    have hpass : Code.exact P a = true ∧
        shifted i j k (width c.degree) (height c.degree) (a.den/2^74) (Code.data P a) c = true :=
      Bool.and_eq_true_iff.mp (by simpa only [accepts, dif_pos hq] using! hc)
    fun x y z hx hy hz hΔ =>
      let r := val x y z (axR i j)
      let s := val x y z (axS i k)
      let t := val x y z (axT i)
      have hsign := shifted_sound hpass.2 hs x y z hx hy hz hΔ
      have hr := hsign.trans_eq (Code.sound hpass.1 r s t)
      (nonneg_of_mul_nonneg_right hr (Nat.cast_pos.mpr a.pos)).trans_eq
        (combine_value hd e (width_ok c.degree) hq r s t)
  else False.elim (by simp [accepts,hq] at hc)

end
end T17.Anchors.MarkCode.Expand


