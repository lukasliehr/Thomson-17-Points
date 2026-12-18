import T17.LabelsFloor
import T17.SeparationExactAxes

/-! Homogenize arithmetic expressions under three affine substitutions.
The external power of the denominator follows the total syntactic degree. -/
namespace T17.Labels.Floor
open T17.Separation.Poly
noncomputable section

def total : Expr → ℕ
  | .lit _ => 0
  | .var _ => 1
  | .neg a => total a
  | .plus a b => max (total a) (total b)
  | .times a b => total a + total b

def lift (m : ℕ) (v : Fin 3 → Expr) : Expr → Expr
  | .lit k => .lit k
  | .var i => v i
  | .neg a => -(lift m v a)
  | .plus a b =>
      let n := max (total a) (total b)
      Expr.lit (m^(n-total a)) * lift m v a + Expr.lit (m^(n-total b)) * lift m v b
  | .times a b => lift m v a * lift m v b

theorem align (m : ℕ) (x : ℝ) {i n : ℕ} (h : i ≤ n) :
    ((m^(n-i) : ℕ):ℝ) * ((m:ℝ)^i * x) = (m:ℝ)^n * x := by
  rw [Nat.cast_pow,← mul_assoc,← pow_add,Nat.sub_add_cancel h]

theorem lift_eq (m : ℕ) (v : Fin 3 → Expr) (x y t u r s : ℝ)
    (h : ∀ i, (v i).value x y t = (m:ℝ) * ![u,r,s] i) :
    ∀ e : Expr, (lift m v e).value x y t = (m:ℝ)^(total e) * e.value u r s
  | .lit k => by simp only [lift,total,Expr.v_lit,pow_zero,one_mul]
  | .var i => by simp only [lift,total,h,pow_one,Expr.v_var]
  | .neg a => by
    simp only [lift,total,Expr.v_neg,lift_eq m v x y t u r s h a]
    exact (mul_neg _ _).symm.trans (congrArg (_ * ·) (Expr.v_neg a u r s).symm)
  | .plus a b => by
    rw [lift,Expr.v_add,Expr.v_mul,Expr.v_mul,lift_eq m v x y t u r s h a,
      lift_eq m v x y t u r s h b,Expr.v_lit,Expr.v_lit,
      align _ _ (le_max_left _ _),align _ _ (le_max_right _ _)]
    exact (mul_add _ _ _).symm.trans (congrArg (_ * ·) (Expr.v_add a b u r s).symm)
  | .times a b => by
    rw [lift,Expr.v_mul,lift_eq m v x y t u r s h a,lift_eq m v x y t u r s h b,total,pow_add]
    exact (mul_mul_mul_comm _ _ _ _).trans (congrArg (_ * ·) (Expr.v_mul a b u r s).symm)

def change (m : ℕ) (v : Fin 3 → Expr) (n : ℕ) (e : Expr) :=
  Expr.lit (m^(n-total e)) * lift m v e

theorem change_eq (m : ℕ) (v : Fin 3 → Expr) (x y t u r s : ℝ)
    (h : ∀ i, (v i).value x y t = (m:ℝ) * ![u,r,s] i)
    {n : ℕ} {e : Expr} (ht : total e ≤ n) :
    (change m v n e).value x y t = (m:ℝ)^n * e.value u r s := by
  rw [change, Expr.v_mul,Expr.v_lit,lift_eq m v x y t u r s h,align _ _ ht]

end
end T17.Labels.Floor

