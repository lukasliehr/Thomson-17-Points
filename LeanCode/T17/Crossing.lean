import T17.Frame

/-! The short spherical edge or triangle cannot contain a third or fourth site. -/
open scoped RealInnerProductSpace
open Finset
noncomputable section
namespace T17.Crossing

abbrev Label := Fin 17

def shell (Y : Config) (s : Finset Label) (a : Label → ℝ) : V :=
  ∑ i ∈ s, a i • Y i

variable {Y : Config} {s : Finset Label} {a : Label → ℝ}

theorem unit_sum_sq (h1 : ∑ i ∈ s, a i = 1) (hs : s.card ≤ 3) :
    1/3 ≤ ∑ i ∈ s, a i ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) a
  simp [h1] at h
  linarith only [h, mul_le_mul_of_nonneg_right (show (s.card:ℝ) ≤ 3 by exact_mod_cast hs)
    (sum_nonneg (s := s) fun i _ => sq_nonneg (a i))]

theorem shell_dot (Y : Config) (s : Finset Label) (a : Label → ℝ) (i : Label) :
    ⟪Y i, shell Y s a⟫ = ∑ j ∈ s, a j * gram Y i j := by
  simp only [shell, gram, inner_sum, real_inner_smul_right]

theorem shell_dot_lower (hy : admissible Y)
    (hedge : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 0.33 ≤ gram Y i j)
    (ha : ∀ i ∈ s, 0 ≤ a i) (h1 : ∑ i ∈ s, a i = 1)
    {i : Label} (hi : i ∈ s) : 0.33 + 0.67*a i ≤ ⟪Y i, shell Y s a⟫ := by
  have h (j : Label) (hj : j ∈ s) : 0.33 + (if i = j then 0.67 else 0) ≤ gram Y i j := by
    by_cases e : i = j
    · norm_num [e, gram, hy.2]
    · simpa [e] using hedge i hi j hj e
  have hh := sum_le_sum (s := s) (fun j hj => mul_le_mul_of_nonneg_left (h j hj) (ha j hj))
  simpa [shell_dot, mul_add, sum_add_distrib, ← sum_mul, h1, mul_ite, hi, mul_comm] using hh

theorem shell_norm (hy : admissible Y)
    (hedge : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 0.33 ≤ gram Y i j)
    (ha : ∀ i ∈ s, 0 ≤ a i) (h1 : ∑ i ∈ s, a i = 1) :
    0.33 + 0.67 * (∑ i ∈ s, a i^2) ≤ ‖shell Y s a‖ ^ 2 := by
  have hh := sum_le_sum (s := s) (fun i hi =>
    mul_le_mul_of_nonneg_left (shell_dot_lower hy hedge ha h1 hi) (ha i hi))
  rw [← real_inner_self_eq_norm_sq, show ⟪shell Y s a, shell Y s a⟫ =
      ∑ i ∈ s, a i * ⟪Y i, shell Y s a⟫ by
    simp only [shell, sum_inner,real_inner_smul_left]]
  simp only [mul_add, sum_add_distrib, ← sum_mul, h1, one_mul] at hh
  simpa only [mul_sum, sq, mul_left_comm (a _) (0.67:ℝ)] using hh

theorem shell_upper (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.734)
    (ha : ∀ i ∈ s, 0 ≤ a i) (h1 : ∑ i ∈ s, a i = 1)
    {k : Label} (hk : k ∉ s) : ⟪Y k, shell Y s a⟫ ≤ 0.734 :=
  calc
    _ = ∑ j ∈ s, a j * gram Y k j := shell_dot _ _ _ _
    _ ≤ ∑ j ∈ s, a j * 0.734 := sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (hc k j (fun e => hk (e ▸ hj))) (ha j hj)
    _ = _ := by rw [← sum_mul, h1, one_mul]

theorem empty_triangle (hy : admissible Y) (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.734)
    (hs : s.card ≤ 3) (hedge : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 0.33 ≤ gram Y i j)
    (ha : ∀ i ∈ s, 0 ≤ a i) (h1 : ∑ i ∈ s, a i = 1)
    {k : Label} (hk : k ∉ s) :
    shell Y s a ≠ ‖shell Y s a‖ • Y k := by
  intro he
  have h := shell_upper hc ha h1 hk
  rw [he, real_inner_smul_right, real_inner_self_eq_norm_sq, hy.2, one_pow, mul_one] at h
  nlinarith [norm_nonneg (shell Y s a), shell_norm hy hedge ha h1, unit_sum_sq h1 hs]
end T17.Crossing
