import T17.LabelsMarkedSum

namespace T17.Anchors.MarkCode
open T17.Rank (Fraction)
open T17.Rank.Fraction CAP.Bernstein T17.Separation.Poly
noncomputable section

def partialBox (n : ℕ) : Params := ⟨n,1280,1022,0,1,0,1,0,1,0,1,0,1,0,1,0,1⟩

def tested (n d : ℕ) (a : Fraction) : Bool :=
  Nat.beq (Nat.mul (markUnit / a.den) a.den) markUnit &&
    T17.Separation.Poly.check (partialBox n) d 1 (Expr.lit (markUnit / a.den) * a.num)

theorem exact_value {n d : ℕ} {a : Fraction} (h : tested n d a = true) (x y z : ℝ) :
    pEval (partialBox n) d x y z = markUnit * val x y z a :=
  let ⟨hf,hp⟩ := Bool.and_eq_true_iff.mp h
  have hx : ((markUnit / a.den:ℕ):ℝ) * a.num.value x y z =
      pEval (partialBox n) d x y z := by
    simpa only [Expr.v_mul, Expr.v_lit, Nat.cast_one, one_mul] using
      T17.Separation.Poly.check_sound hp x y z
  have hh : ((markUnit / a.den:ℕ):ℝ) * (a.den:ℝ) = markUnit := by
    exact_mod_cast (show markUnit/a.den*a.den = markUnit from Nat.eq_of_beq_eq_true hf)
  have hn : (a.den:ℝ) ≠ 0 := (Nat.cast_pos.mpr a.pos).ne'
  by rw [val, ← mul_div_assoc, ← hh,mul_right_comm,mul_div_cancel_right₀ _ hn,hx]

theorem exact_data {n d : ℕ} {a : Fraction} (h : tested n d a = true) :
    dataOk (partialBox n) d = true :=
  let h1 := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h1.1).1).1).2

end
end T17.Anchors.MarkCode

