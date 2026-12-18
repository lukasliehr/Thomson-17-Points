import T17.FactorPos
import T17.FactorCoord

/-! Evaluation of the bilinear forms of the three-coordinate blocks. -/
noncomputable section
namespace T17.Factor

open Finset Matrix
open scoped RealInnerProductSpace

abbrev Axis := Fin 3
abbrev Block := Axis → Axis → ℝ

def bilin (x y : V) (A : Block) : ℝ :=
  ∑ a, ∑ b, x a * (A a b * y b)

theorem bilin_add (x y : V) (A C : Block) :
    bilin x y (fun a b => A a b + C a b) = bilin x y A + bilin x y C := by
  simp only [bilin, add_mul, mul_add, sum_add_distrib]

theorem bilin_sub (x y : V) (A C : Block) :
    bilin x y (fun a b => A a b - C a b) = bilin x y A - bilin x y C := by
  simp only [bilin, sub_mul, mul_sub, sum_sub_distrib]

theorem bilin_sum {n : ℕ} (x y : V) (A : Fin n → Block) :
    bilin x y (fun a b => ∑ i, A i a b) = ∑ i, bilin x y (A i) := by
  simp only [bilin, sum_mul, mul_sum]
  exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm

theorem bilin_outer (x y p q : V) (c : ℝ) :
    bilin x y (fun a b => c * p a * q b) = c * ⟪p,x⟫ * ⟪q,y⟫ := by
  simp only [bilin, PiLp.inner_apply, Real.inner_apply, mul_sum, sum_mul]
  exact (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring).trans sum_comm

theorem bilin_diag (x y : V) (c : ℝ) :
    bilin x y (fun a b => c * (if a = b then 1 else 0)) = c * ⟪x,y⟫ := by
  simp [bilin, PiLp.inner_apply, mul_sum, mul_comm, mul_left_comm]

theorem frame_val (h : ℝ) (a b : Axis) :
    mat 3 frameE h a b = (∑ i, X h i a * X h i b) - 5.64 * (if a = b then 1 else 0) := by
  norm_num [mat, frameE, total_val, coord_val, delta, Fin.val_inj, apply_ite (fun x : Expr => x.val h)]

theorem frame_pos {h : ℝ} (hh : Within h) : (mat 3 frameE h).PosDef :=
  mat_pos frameE hh (fun a b => by
    simp only [frame_val, mul_comm, eq_comm]) frame_cert

theorem frame_form (h : ℝ) (v : V) :
    bilin v v (mat 3 frameE h) = (∑ i, ⟪X h i, v⟫^2) - 5.64 * ‖v‖^2 := by
  rw [show (mat 3 frameE h : Block) = _ from funext fun a => funext fun b => frame_val h a b]
  rw [bilin_sub, bilin_diag, real_inner_self_eq_norm_sq,
    bilin_sum v v (fun i : Fin 17 => fun a b => X h i a * X h i b)]
  exact congrArg (· - 5.64 * ‖v‖^2) (sum_congr rfl fun i _ => by
    simpa only [one_mul, sq] using bilin_outer v v (X h i) (X h i) 1)

theorem frame_bound {h : ℝ} (hh : Within h) (v : V) :
    5.64 * ‖v‖^2 ≤ ∑ i, ⟪X h i,v⟫^2 := by
  have hp := (frame_pos hh).posSemidef.dotProduct_mulVec_nonneg v.ofLp
  rw [← sub_nonneg, ← frame_form]
  simpa only [bilin, dotProduct, mulVec, star_trivial, Pi.star_apply, mul_sum] using hp

end T17.Factor

