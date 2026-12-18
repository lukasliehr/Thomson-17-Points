import T17.RankStripeDigits

/-!
# Exact signed range of a row convolution
With bias 2^64 and 65 input bits the absolute sum of 17 products
is strictly smaller than 2^135. Each row therefore fits at scale 136.
-/
noncomputable section
namespace T17.Rank.Fast.Stripe
open CAP CAP.PSD Finset

theorem pad_eq : pad = 2^135 := rfl
theorem bias_eq : bias = 2^64 := rfl
theorem pad_bound : 2*pad = 2^width := by decide

theorem abs_digit {x : ℕ} (hx : colOk width 17 65 x = true) (i : Fin 17) :
    |(slot width x i : ℤ)-bias| ≤ (bias:ℤ) :=
  have hc := (colOk_sound width 17 65 _ (by decide) (by decide) hx).2 i i.isLt
  by rw [bias_eq, abs_le]; constructor <;> omega

theorem abs_dot {x y : ℕ} (hx : colOk width 17 65 x = true)
    (hy : colOk width 17 65 y = true) :
    |dot x y| < (pad:ℤ) := by
  rw [dot_eq hx hy]
  refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) ?_
  have he : (∑ _ : Fin 17, (bias:ℤ) * bias) < pad := by
    norm_num [bias_eq,pad_eq]
  refine lt_of_le_of_lt ?_ he
  exact sum_le_sum fun i _ => by
    rw [abs_mul]
    exact mul_le_mul (abs_digit hx i) (abs_digit hy i) (abs_nonneg _) (Nat.cast_nonneg _)

def biased (x y : ℕ) :=
  dotP width 17 x (revP width y 17) + (pad+17*(bias*bias)) -
    bias*(terms y+terms x)

theorem bias_charge {x y : ℕ} (hx : colOk width 17 65 x = true)
    (hy : colOk width 17 65 y = true) :
    bias*(terms y+terms x) ≤ dotP width 17 x (revP width y 17) + (pad+17*(bias*bias)) :=
  have hm := (abs_lt.mp (abs_dot hx hy)).1
  by
    simp only [dot,Nat.add_eq,Nat.mul_eq, Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hm
    exact_mod_cast (show (bias:ℤ)*(terms y+terms x) ≤
      (dotP width 17 x (revP width y 17):ℤ) + (pad+17*((bias:ℤ)*bias)) by linarith only [hm])

theorem biased_eq {x y : ℕ} (hx : colOk width 17 65 x = true)
    (hy : colOk width 17 65 y = true) :
    (biased x y : ℤ) = dot x y + pad := by
  rw [biased, Nat.cast_sub (bias_charge hx hy)]
  simp only [dot, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem biased_lt {x y : ℕ} (hx : colOk width 17 65 x = true)
    (hy : colOk width 17 65 y = true) :
    biased x y < 2^width :=
  have hp : (biased x y : ℤ) < 2*(pad:ℤ) := by
    rw [biased_eq hx hy]
    linarith only [(abs_lt.mp (abs_dot hx hy)).2]
  by rw [←pad_bound]; exact_mod_cast hp

end T17.Rank.Fast.Stripe

