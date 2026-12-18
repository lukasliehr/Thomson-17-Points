import T17.MarkedWFloor
import T17.MarkedRawShift

/-! Move each factor to its smaller chart first. Only the final
multiplication and lower coefficient comparison use degree 28. -/
namespace T17.Anchors.MarkCode.Expand
noncomputable section
open T17.Anchors.PlainProof
open CAP.Bernstein
open T17.Rank.Fraction
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

abbrev W₀ := 2688
abbrev H₀ := 1088
abbrev H₁ := 2512
abbrev W₁ := 5440

variable {n : ℕ} {i : Case} {j k : Band}

def ready (i : Case) (j k : Band) (a : Code W₀ (n+1)) :=
  let P := wideBox i j k n W₀ H₀
  Code.exact P a && rawOK i j k n W₀ H₀ H₁ (Code.data P a)

def move {q : ℕ} (a : Code W₀ (n+1)) (h : ready i j k a = true)
    (hn : n+1 ≤ 15) (hq : n+1 ≤ q) : Code W₁ q :=
  let P := wideBox i j k n W₀ H₀
  let data := transformed P H₁ (Code.data P a)
  let ht := raw_data (i := i) (j := j) (k := k) (n := n) (V := W₀) (aH := H₀)
    (H := H₁) (data := Code.data P a) (Bool.and_eq_true_iff.mp (show (Code.exact P a && rawOK i j k n W₀ H₀ H₁ (Code.data P a)) = true from h)).2
  ⟨Atom.table data ht hn hq (by decide : W₀ ≤ W₁) (by decide : H₁ < W₀),
    (10^10)^(3*n) * a.den, Nat.mul_pos (by positivity) a.pos⟩

theorem move_value {q : ℕ} (a : Code W₀ (n+1)) (h : ready i j k a = true)
    (hn : n+1 ≤ 15) (hq : n+1 ≤ q) (x y z : ℝ) :
    (move a h hn hq).value x y z =
      a.value (val x y z (axR i j)) (val x y z (axS i k)) (val x y z (axT i)) :=
  let P := wideBox i j k n W₀ H₀
  let d := Code.data P a
  have hr : rawOK i j k n W₀ H₀ H₁ d = true := (Bool.and_eq_true_iff.mp h).2
  have ha : Code.exact P a = true := (Bool.and_eq_true_iff.mp h).1
  by
    change (raw (target P H₁) (transformed P H₁ d)).value x y z /
      (((10^10)^(3*n) * a.den : ℕ) : ℝ) = _
    rw [raw_value, raw_values hr, Code.sound ha]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc]
    exact mul_div_cancel_left₀ _ (mul_ne_zero (by positivity) (Nat.cast_ne_zero.mpr a.pos.ne'))

def firstFactor (i : Case) (d : Tables) : Code W₀ (14+1) :=
  even d.a d.ha (by decide) (by decide) +
    Code.fromExpr (Rat.fee (endpointWitness (firstID i)) (unique i) (var 2) (var 0) (var 1))

def secondFactor (d : Tables) : Code W₀ (13+1) :=
  ⟨Atom.table d.c d.hc (by decide) (by decide) (by decide : 2048 ≤ W₀)
    (by decide),markUnit,unit_pos⟩

theorem first_value {d : Tables} (h : Correct d i j k) (x y z : ℝ) :
    (firstFactor i d).value x y z = markedValue i j k z x y := by
  simp only [firstFactor, Code.value_add, Code.value_fromExpr, even_eq,
    h.ha, mul_div_cancel_left₀ _ (show (markUnit:ℝ) ≠ 0 from Nat.cast_ne_zero.mpr unit_pos.ne'),
    Rat.fee_val, var_val, markedValue]
  rfl

theorem second_value {d : Tables} (h : Correct d i j k) (x y z : ℝ) :
    (secondFactor d).value x y z = fitQ 10 j k z x y :=
  have hv := (raw_value oddProto d.c x y z).trans (h.hc x y z)
  by
    change (raw oddProto d.c).value x y z / markUnit = _
    rw [hv,mul_div_cancel_left₀ _ (show (markUnit:ℝ) ≠ 0 from Nat.cast_ne_zero.mpr unit_pos.ne')]


end
end T17.Anchors.MarkCode.Expand
