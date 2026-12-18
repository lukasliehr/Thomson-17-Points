import T17.MarkedWMove

/-! # Degree-28 radical comparison

For an unmarked point use P² - Q² Δ. Both factors reach the unit
cube before their squares are packed, so every affine shift remains
a degree-14 or degree-13 operation.
-/
namespace T17.Anchors.MarkCode.Expand
open CAP.Bernstein T17.Anchors.PlainProof Rank.Fraction
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 8192

variable {j k : Band} {d : Tables}

def radical (hp : ready 8 j k (firstFactor 8 d) = true)
    (hq : ready 8 j k (secondFactor d) = true) : Code W₁ 29 :=
  let p := move _ hp (by decide) (by decide : 14+1 ≤ 29)
  let q := move _ hq (by decide) (by decide : 13+1 ≤ 29)
  let z := Code.fromExpr (Rat.detF (axT 8) (axR 8 j) (axS 8 k))
  p*p - q*q*z

theorem radical_eq (h : Correct d 8 j k) (hp : ready 8 j k (firstFactor 8 d) = true)
    (hq : ready 8 j k (secondFactor d) = true) (x y z : ℝ) :
    (radical hp hq).value x y z = test 8 j k true (val x y z (axT 8))
      (val x y z (axR 8 j)) (val x y z (axS 8 k)) := by
  simp only [radical, Code.value_sub, Code.value_mul, Code.value_fromExpr, move_value,
    first_value h, second_value h, Rat.det_val, test, show small 8 = false by decide,
    show unique 8 = false by decide, Bool.false_eq_true, if_false, if_true,
    show firstID 8 = 10 by decide]

private theorem extension {m n : ℕ} (a : Code W₁ m) (h : m = n) (x y z : ℝ) :
    ((h ▸ a) : Code W₁ n).value x y z = a.value x y z :=
  by cases h; rfl

def sqOK (hp : ready 8 j k (firstFactor 8 d) = true)
    (hq : ready 8 j k (secondFactor d) = true) (c : Certificate) : Bool :=
  if h : 29 = c.box.n+1 then
    let a : Code W₁ (c.box.n+1) := h ▸ radical hp hq
    passes c.box 512 c.y (guard 8 j k) &&
      floorCheck c.box W₁ (a.den / 2^74) c.x a.numerator
  else false

theorem sq_sound (h : Correct d 8 j k)
    (hp : ready 8 j k (firstFactor 8 d) = true)
    (hq : ready 8 j k (secondFactor d) = true) {c : Certificate}
    (hc : sqOK hp hq c = true) (hs : Labels.Floor.Safe c.box c.x c.y) : InCube 8 j k true :=
  fun x y z hx hy hz hd =>
    have he : 29 = c.box.n+1 := by
      by_contra hn
      simp only [sqOK, dif_neg hn, Bool.false_eq_true] at hc
    let a : Code W₁ (c.box.n+1) := he ▸ radical hp hq
    have hpair : passes c.box 512 c.y (guard 8 j k) = true ∧
        floorCheck c.box W₁ (a.den / 2^74) c.x a.numerator = true := by
      simp only [sqOK, dif_pos he, Bool.and_eq_true] at hc
      exact hc
    have hY := lower_bound (f := guard 8 j k) hpair.1 hx.1 hy.1 hz.1
    have h0 : pEval c.box c.y x y z ≤ 0 :=
      hY.trans ((congrArg ((2:ℝ)^74 * ·) (guard_val 8 j k x y z)).le.trans
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (neg_nonpos.mpr hd)))
    have hx' := point (a := a) hpair.2 hx.1 hy.1 hz.1 (hs x y z hx hy hz h0)
    have hm : a.value x y z = (radical hp hq).value x y z := by
      unfold a
      exact extension _ he x y z
    hx'.trans_eq (hm.trans (radical_eq h hp hq x y z))

end
end T17.Anchors.MarkCode.Expand


