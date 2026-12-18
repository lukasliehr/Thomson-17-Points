import T17.FactorBlocks

/-! Evaluate the block form on a displacement satisfying the gauge. -/
noncomputable section
namespace T17.Factor

open Matrix Finset
open scoped RealInnerProductSpace

/-- Read the displacement in the same row-major order as the certificate. -/
def flatten (d : Config) (r : Fin 51) : ℝ :=
  let t := (finProdFinEquiv (m:=17) (n:=3)).symm r
  d t.1 t.2

@[simp] theorem flatten_index (d : Config) (i : Site) (a : Axis) :
    flatten d (index i a) = d i a := by
  simp [flatten, index]

theorem sum51 (f : Fin 51 → ℝ) : ∑ r, f r = ∑ i : Site, ∑ a : Axis, f (index i a) :=
  ((finProdFinEquiv (m:=17) (n:=3)).sum_comp f).symm.trans (Fintype.sum_prod_type _)

theorem form_nonneg {h : ℝ} (hh : Within h) (d : Config) :
    0 ≤ ∑ i, ∑ j, bilin (d i) (d j) (Bblock h i j) := by
  have hp := (matrix_pos hh).posSemidef.dotProduct_mulVec_nonneg (flatten d)
  simp only [dotProduct, mulVec, star_trivial, Pi.star_apply, sum51, flatten_index,
    block_val hh, mul_sum] at hp
  exact hp.trans_eq (sum_congr rfl fun _ _ => sum_comm)

def charge (h : ℝ) (d : Config) (i j : Site) : ℝ :=
  if i = j then 0 else
    alpha h i j * ⟪X h j,d i⟫ * ⟪X h j,d i⟫ -
    beta h i j * ⟪X h i,X h j⟫ * ⟪d i,d i⟫

def mixed (h : ℝ) (d : Config) (i j : Site) : ℝ :=
  if i = j then 0 else
    alpha h i j * ⟪X h j,d i⟫ * ⟪X h i,d j⟫ +
    beta h i j * ⟪d i,d j⟫

theorem charge_bilin {h : ℝ} (hh : Within h) (d : Config) (i : Site) :
    bilin (d i) (d i) (Ablock h i i) = ∑ j, charge h d i j := by
  rw [show Ablock h i i = _ from funext fun a => funext fun b => A_same hh i a b,
    bilin_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : i = j
  · simp [charge, e, bilin]
  · simp only [if_neg e, charge, bilin_sub, bilin_outer, dlt, bilin_diag]

theorem mixed_bilin {h : ℝ} (hh : Within h) (d : Config) {i j : Site} (e : i ≠ j) :
    bilin (d i) (d j) (Ablock h i j) = mixed h d i j := by
  rw [show Ablock h i j = _ from funext fun a => funext fun b => A_diff hh e a b,
    bilin_add, bilin_outer, mixed, if_neg e]
  exact congrArg (_ + ·) (bilin_diag (d i) (d j) (beta h i j))

theorem charge_mixed (h : ℝ) (d : Config) (i j : Site) :
    charge h d i j + charge h d j i + 2 * mixed h d i j =
      if i = j then 0 else localTerm (X h) d i j := by
  by_cases e : i = j
  · simp [charge, mixed, e]
  · simp only [charge, mixed, localTerm, if_neg e, if_neg (Ne.symm e), alpha, beta,
      real_inner_self_eq_norm_sq, norm_sub_rev (X h j) (X h i),
      real_inner_comm (X h j) (X h i)]
    ring

theorem row_A {h : ℝ} (hh : Within h) (d : Config) (i : Site) :
    (∑ j, bilin (d i) (d j) (Ablock h i j)) =
      (∑ j, charge h d i j) + ∑ j, mixed h d i j := by
  rw [← charge_bilin hh d i, ← Fintype.sum_ite_eq i (fun j => bilin (d i) (d j) (Ablock h i j)), ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : i = j
  · simp [e, mixed]
  · simp only [if_neg e, zero_add, mixed_bilin hh d e]

theorem sum_A {h : ℝ} (hh : Within h) (d : Config) :
    (∑ i, ∑ j, bilin (d i) (d j) (Ablock h i j)) = localQuad (X h) d := by
  simp only [row_A hh, localQuad, ← charge_mixed, sum_add_distrib, ← mul_sum]
  linarith [show (∑ i, ∑ j, charge h d j i) = (∑ i, ∑ j, charge h d i j) from sum_comm]

private theorem coord_0 (h : ℝ) (i : Site) : (coord i 0).val h = X h i 0 := coord_val h i 0
private theorem coord_1 (h : ℝ) (i : Site) : (coord i 1).val h = X h i 1 := coord_val h i 1
private theorem coord_2 (h : ℝ) (i : Site) : (coord i 2).val h = X h i 2 := coord_val h i 2

theorem cross_zero {h : ℝ} (d : Config) (hg : gauge (X h) d) (k : Axis) :
    ∑ i, ⟪crossV h i k,d i⟫ = 0 := by
  fin_cases k <;> simp [crossV, PiLp.inner_apply, Fin.sum_univ_three, cross, sum_add_distrib, coord_0, coord_1, coord_2]
  · exact neg_add_eq_zero.mpr (hg 1 2)
  · exact add_neg_eq_zero.mpr (hg 0 2)
  · exact neg_add_eq_zero.mpr (hg 0 1)

def rot (h : ℝ) (d : Config) (i j : Site) : ℝ :=
  ∑ k, 10 * ⟪crossV h i k,d i⟫ * ⟪crossV h j k,d j⟫

theorem row_rot {h : ℝ} (d : Config) (hg : gauge (X h) d) (i : Site) :
    ∑ j, rot h d i j = 0 := by
  simp only [rot]
  rw [sum_comm]
  simp only [← mul_sum, cross_zero d hg, mul_zero, sum_const_zero]

theorem B_bilin (h : ℝ) (d : Config) (i j : Site) :
    bilin (d i) (d j) (Bblock h i j) =
      bilin (d i) (d j) (Ablock h i j) +
      (if i = j then 600 * ⟪X h i,d i⟫^2 - 0.0115 * ‖d i‖^2 else 0) +
      rot h d i j := by
  unfold Bblock
  rw [bilin_add, bilin_add, bilin_sum]
  by_cases e : i = j
  · simp only [e, if_true, bilin_sub, bilin_outer, dlt, bilin_diag,
      real_inner_self_eq_norm_sq, rot, sq, ← mul_assoc]
  · simp only [if_neg e, bilin_outer, rot, show bilin (d i) (d j) (fun _ _ => 0) = 0 by simp [bilin]]

theorem lower_bound {h : ℝ} (hh : Within h) (d : Config) (hg : gauge (X h) d) :
    0.0115 * mass d ≤ localQuad (X h) d + 600 * ∑ i, ⟪X h i,d i⟫^2 := by
  have hp := form_nonneg hh d
  simp only [B_bilin, sum_add_distrib, row_rot d hg, add_zero, sum_ite_eq,
    mem_univ, if_true, sum_A hh, sum_sub_distrib, ← mul_sum] at hp
  exact sub_nonneg.mp (by rwa [mass, add_sub_assoc])

/-- The 107-place critical bracket lies in the wider interval
on which the quadratic factor was checked. -/
theorem within_bracket {h : ℝ} (hl : H < h) (hu : h < H + 3 / 10^107) :
    Within h :=
  ⟨(by norm_num [H] : (609557599055 : ℝ) / 10^12 ≤ H).trans hl.le,
    hu.le.trans (by norm_num [H])⟩

theorem localBounds {h : ℝ} (hh : Within h) : LocalBounds (X h) :=
  ⟨frame_bound hh, pair_bound hh, lower_bound hh⟩

end T17.Factor

