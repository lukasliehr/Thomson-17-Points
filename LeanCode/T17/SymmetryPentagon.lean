import T17.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! Coordinates and trigonometric identities for the pentagonal rings. -/

noncomputable section
open scoped RealInnerProductSpace
open Real

namespace T17.Pentagon

abbrev Idx := ZMod 5
abbrev Iso := V ≃ₗᵢ[ℝ] V
abbrev Group5 := DihedralGroup 5 × Multiplicative (ZMod 2)

def θ (i : Idx) : ℝ := 2 * π * i.val / 5
def C (i : Idx) : ℝ := cos (θ i)
def S (i : Idx) : ℝ := sin (θ i)
def P : V := !₂[0, 0, 1]
def Y : V := !₂[0, 1, 0]
def R (i : Idx) : V := !₂[C i, S i, 0]

theorem dot (x y : V) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, mul_comm, add_assoc]

@[simp] theorem C_zero : C 0 = 1 := by simp [C, θ]
@[simp] theorem S_zero : S 0 = 0 := by simp [S, θ]
theorem cs_sq (i : Idx) : C i ^ 2 + S i ^ 2 = 1 := Real.cos_sq_add_sin_sq _
theorem angle_sum (i j : Idx) :
    θ (i+j) = θ i + θ j - ((i.val+j.val)/5 : ℕ) * (2 * π) :=
  have h : ((i+j).val : ℝ) + 5 * (((i.val+j.val)/5 : ℕ) : ℝ) = i.val + (j.val : ℝ) := by
    exact_mod_cast (show (i+j).val + 5 * ((i.val+j.val)/5) = i.val + j.val by
      rw [ZMod.val_add, Nat.mod_add_div])
  by unfold θ; linear_combination (2*π/5) * h

theorem C_add (i j : Idx) : C (i+j) = C i * C j - S i * S j := by
  simp only [C, S, angle_sum, cos_sub_nat_mul_two_pi, cos_add]

theorem S_add (i j : Idx) : S (i+j) = S i * C j + C i * S j := by
  simp only [C, S, angle_sum, sin_sub_nat_mul_two_pi, sin_add]

theorem C_neg (i : Idx) : C (-i) = C i :=
  have hc : 1 = C (-i) * C i - S (-i) * S i := by simpa using C_add (-i) i
  have hs : 0 = S (-i) * C i + C (-i) * S i := by simpa using S_add (-i) i
  by linear_combination -C i * hc - S i * hs - C (-i) * cs_sq i

theorem S_neg (i : Idx) : S (-i) = -S i :=
  have hc : 1 = C (-i) * C i - S (-i) * S i := by simpa using C_add (-i) i
  have hs : 0 = S (-i) * C i + C (-i) * S i := by simpa using S_add (-i) i
  by linear_combination S i * hc - C i * hs - S (-i) * cs_sq i

theorem S_one_pos : 0 < S 1 :=
  sin_pos_of_pos_of_lt_pi (by rw [θ, show (1:Idx).val = 1 by decide, Nat.cast_one]; linarith [pi_pos]) (by rw [θ, show (1:Idx).val = 1 by decide, Nat.cast_one]; linarith [pi_pos])

theorem dot_R (i j : Idx) : ⟪R i, R j⟫ = C (i-j) := by
  simp [dot, R, sub_eq_add_neg, C_add, C_neg, S_neg]

@[simp] theorem dot_P (x : V) : ⟪x, P⟫ = x 2 := by simp [dot, P]
@[simp] theorem dot_RP (i : Idx) : ⟪R i, P⟫ = 0 := by simp [R]
@[simp] theorem dot_PR (i : Idx) : ⟪P, R i⟫ = 0 := by simp [P, R, dot]
@[simp] theorem dot_PP : ⟪P, P⟫ = 1 := by rw [dot_P]; simp [P]

def c : ℝ := cos (π / 5)

theorem c_bounds : 80 / 100 < c ∧ c < 81 / 100 :=
  have hs : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  by rw [c, Real.cos_pi_div_five]; constructor <;> nlinarith [Real.sqrt_nonneg 5]

theorem C_one : C 1 = 2 * c ^ 2 - 1 :=
  have e : θ 1 = 2 * (π / 5) := by rw [θ, show (1:Idx).val = 1 by decide, Nat.cast_one]; ring
  by rw [C, e, Real.cos_two_mul, c]

theorem C_two : C 2 = -c :=
  have e : θ 2 = π - π / 5 := by rw [θ, show (2:Idx).val = 2 by decide, Nat.cast_ofNat]; ring
  by rw [C, e, Real.cos_pi_sub, c]

theorem C_one_bounds : 28 / 100 < C 1 ∧ C 1 < 32 / 100 := by
  rw [C_one]; constructor <;> nlinarith [c_bounds.1, c_bounds.2]

theorem idx_cases (i : Idx) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = -2 ∨ i = -1 :=
  (by decide : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = -2 ∨ i = -1) i

theorem C_range (i : Idx) : -1 < C i ∧ (C i = 1 → i = 0) := by
  rcases idx_cases i with rfl | rfl | rfl | rfl | rfl <;>
    (try simp only [C_neg, C_two, C_zero]) <;> constructor <;>
    (try intro h) <;> first | trivial | linarith [c_bounds.2, c_bounds.1, C_one_bounds.1, C_one_bounds.2]

theorem R_injective : Function.Injective R := fun i j e =>
  sub_eq_zero.mp ((C_range (i-j)).2 (by rw [← dot_R, e, dot_R, sub_self, C_zero]))

theorem R_not_neg (i j : Idx) : R i ≠ - R j := fun e =>
  (ne_of_gt (C_range (i-j)).1) (by rw [← dot_R, e, inner_neg_left, dot_R, sub_self, C_zero])

theorem decomp (x : V) : x = x 0 • R 0 + x 1 • Y + x 2 • P := by
  ext i
  fin_cases i <;> simp [R, Y, P]

theorem iso_ext {g g' : Iso} (hp : g P = g' P) (hx : g (R 0) = g' (R 0)) (hy : g Y = g' Y) :
    g = g' := LinearIsometryEquiv.ext fun x => by
  rw [decomp x, map_add, map_add, map_smul, map_smul, map_smul, hp, hx, hy,
    map_add, map_add, map_smul, map_smul, map_smul]

theorem iso_ext_R {g g' : Iso} (hp : g P = g' P) (hr : ∀ i, g (R i) = g' (R i)) : g = g' :=
  have e : R 1 = C 1 • R 0 + S 1 • Y := by ext i; fin_cases i <;> simp [R, Y]
  have f : C 1 • g' (R 0) + S 1 • g Y = C 1 • g' (R 0) + S 1 • g' Y := by
    simpa only [e, map_add, map_smul, hr 0] using hr 1
  iso_ext hp (hr 0) (smul_right_injective V S_one_pos.ne' (add_left_cancel f))

end T17.Pentagon

