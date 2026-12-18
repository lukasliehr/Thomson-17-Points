import T17.FactorFrame
import T17.LocalDefs

/-! Read the symmetric 51 by 51 matrix as 17 by 17 blocks. -/

noncomputable section
namespace T17.Factor
open Matrix Finset
open scoped RealInnerProductSpace

abbrev Site := Fin 17

def index (i : Site) (a : Axis) : Fin 51 := finProdFinEquiv (i,a)

@[simp] theorem index_site (i : Site) (a : Axis) : (index i a).val / 3 = i.val := by
  simp [index, finProdFinEquiv]
  omega

@[simp] theorem index_axis (i : Site) (a : Axis) : (index i a).val % 3 = a.val := by
  simp [index, finProdFinEquiv]

@[simp] theorem index_eq (i j : Site) (a b : Axis) :
    index i a = index j b ↔ i = j ∧ a = b := by
  simp [index]

def crossV (h : ℝ) (i : Site) (k : Axis) : V :=
  WithLp.toLp 2 fun a : Axis => (cross i a k).val h

def alpha (h : ℝ) (i j : Site) := 1.4765 * (‖X h i - X h j‖⁻¹)^5
def beta (h : ℝ) (i j : Site) := (‖X h i - X h j‖⁻¹)^3 * (2:ℝ)⁻¹
def dlt (a b : Axis) : ℝ := if a = b then 1 else 0

def Ablock (h : ℝ) (i j : Site) : Block := fun a b => (blockA i j a b).val h

theorem A_same {h : ℝ} (hh : Within h) (i : Site) (a b : Axis) :
    Ablock h i i a b =
    ∑ j, if i = j then 0 else
       alpha h i j * X h j a * X h j b - beta h i j * ⟪X h i, X h j⟫ * dlt a b := by
  simp only [Ablock, blockA, beq_iff_eq, if_true, total_val, Fin.val_inj,
    apply_ite (fun x : Expr => x.val h), val_const, Nat.cast_zero, val_mul, val_sub,
    val_inv, cA, Nat.cast_ofNat, fifth_val hh, cube_val hh, coord_val, inner_val, delta,
    Nat.cast_one, alpha, beta, dlt]
  exact sum_congr rfl fun j _ => by
    split
    · rfl
    · ring

theorem A_diff {h : ℝ} (hh : Within h) {i j : Site} (hne : i ≠ j) (a b : Axis) :
    Ablock h i j a b = alpha h i j * X h j a * X h i b + beta h i j * dlt a b := by
  simp only [Ablock, blockA, beq_iff_eq, Fin.val_inj, if_neg hne,
    apply_ite (fun x : Expr => x.val h), val_const, Nat.cast_zero, val_mul, val_add,
    val_inv, cA, Nat.cast_ofNat, fifth_val hh, cube_val hh, coord_val, delta,
    Nat.cast_one, alpha, beta, dlt]
  ring

theorem A_sym {h : ℝ} (hh : Within h) (i j : Site) (a b : Axis) :
    Ablock h i j a b = Ablock h j i b a := by
  by_cases e : i = j
  · simp only [e, A_same hh, dlt, eq_comm, mul_comm, mul_left_comm, mul_assoc]
  · simp only [A_diff hh e, A_diff hh (Ne.symm e), alpha, beta,
      norm_sub_rev (X h j) (X h i), dlt, eq_comm, mul_comm, mul_left_comm]

def Bblock (h : ℝ) (i j : Site) : Block := fun a b =>
  Ablock h i j a b +
    (if i = j then 600 * X h i a * X h i b - 0.0115 * dlt a b else 0) +
    ∑ k, 10 * crossV h i k a * crossV h j k b

theorem B_sym {h : ℝ} (hh : Within h) (i j : Site) (a b : Axis) :
    Bblock h i j a b = Bblock h j i b a := by
  rw [Bblock, Bblock, A_sym hh i j a b]
  by_cases e : i = j
  · simp only [e, if_true, dlt, eq_comm, mul_comm, mul_left_comm, mul_assoc]
  · simp only [if_neg e, if_neg (Ne.symm e), mul_comm, mul_left_comm, mul_assoc]

theorem entry_val (h : ℝ) (i j : Site) (a b : Axis) :
    (entry (index i a) (index j b)).val h = Bblock h i j a b := by
  simp only [entry, index_site, index_axis, val_mul, val_add, val_sub, val_inv,
    val_const, total_val, coord_val, gap, delta, beq_iff_eq, Fin.val_inj, index_eq,
    apply_ite (fun x : Expr => x.val h), Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one,
    Bblock, Ablock, crossV, dlt, WithLp.ofLp_toLp]
  simp only [mul_sum, mul_assoc]
  by_cases he : i = j
  · simp [he]
    ring
  · simp [he]

theorem block_val {h : ℝ} (hh : Within h) (i j : Site) (a b : Axis) :
    localMatrix h (index i a) (index j b) = Bblock h i j a b := by
  simp only [localMatrix, symEntry, apply_ite (fun x : Expr => x.val h), entry_val]
  rw [B_sym hh j i b a, ite_self]

end T17.Factor

