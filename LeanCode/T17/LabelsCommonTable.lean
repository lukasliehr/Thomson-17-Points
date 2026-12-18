import T17.LabelsPieces

namespace T17.Anchors.PlainProof
open T17.Rank (Fraction)
open T17.Rank.Fraction CAP.Bernstein T17.Separation.Poly
noncomputable section

def unit : ℕ := 2^128 * 5^10 * 867^24

def proto : Params := ⟨13,896,448,0,1,0,1,0,1,0,1,0,1,0,1,0,1⟩

def exactTable (d : ℕ) (a : Fraction) : Bool :=
  T17.Separation.Poly.check proto d a.den (Expr.lit unit * a.num)

theorem table_eq {d : ℕ} {a : Fraction} (h : exactTable d a = true) (x y z : ℝ) :
    pEval proto d x y z = unit * val x y z a :=
  have hx : (unit : ℝ) * a.num.value x y z = a.den * pEval proto d x y z := by
    simpa only [Expr.v_mul, Expr.v_lit] using
      T17.Separation.Poly.check_sound (e := Expr.lit unit * a.num) (P := proto) (data := d)
        (c := a.den) h x y z
  have hn : (a.den:ℝ) ≠ 0 := (Nat.cast_pos.mpr a.pos).ne'
  by rw [val, ← mul_div_assoc, hx, mul_div_cancel_left₀ _ hn]

theorem table_data {d : ℕ} {a : Fraction} (h : exactTable d a = true) :
    dataOk proto d = true :=
  let h1 := Bool.and_eq_true_iff.mp h
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h1.1).1).1).2

end
end T17.Anchors.PlainProof

