import T17.PackedFastGram

/-! The signed weights and row budgets of the degree-five natural-number checker. -/
namespace T17.Fast

open Finset CAP

noncomputable section

abbrev Key := Option (Fin 5)

def weight (a b c d e : ℕ) : Key → ℤ
  | none => 2^30
  | some k => (![a,b,c,d,e] k : ℤ) - 17179869184

def lookup : Key → ℕ
  | none => 0
  | some i => i.val + 1

def signed (cols : ℕ → ℕ) (k : Key) : ℤ :=
  (cols (lookup k) : ℤ) - 2^28 * (ones 64 384 : ℤ)

def fieldSum (cols : ℕ → ℕ) (w : Key → ℤ) : ℤ :=
  2^62 * (ones 64 384 : ℤ) + ∑ k, w k * signed cols k

theorem weight_at (a b c d e : ℕ) :
    weight a b c d e none = 2^30 ∧
    weight a b c d e (some 0) = (a:ℤ)-17179869184 ∧
    weight a b c d e (some 1) = (b:ℤ)-17179869184 ∧
    weight a b c d e (some 2) = (c:ℤ)-17179869184 ∧
    weight a b c d e (some 3) = (d:ℤ)-17179869184 ∧
    weight a b c d e (some 4) = (e:ℤ)-17179869184 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem sum_weights (f : Key → ℤ) :
    ∑ k, f k = f none + (f (some 0) + (f (some 1) + (f (some 2) +
      (f (some 3) + f (some 4))))) :=
  (Fintype.sum_option f).trans (congrArg (f none + ·) (sum5 fun k => f (some k)))

theorem abs_nat (x : ℕ) :
    |(x:ℤ)-17179869184| = (x:ℤ) + 2*(↑(17179869184 - x : ℕ) : ℤ) - 17179869184 := by
  rw [abs_eq_max_neg]
  omega

theorem neg_nat (x : ℕ) :
    min 0 ((x:ℤ)-17179869184) = -(↑(17179869184 - x : ℕ) : ℤ) := by omega

theorem loss_eq (a b c d e : ℕ) :
    Packed.loss (weight a b c d e) = -(negatives a b c d e : ℤ) := by
  simp only [Packed.loss, sum_weights, weight_at a b c d e, negatives, s5_eq, Nat.cast_add, neg_nat, Nat.sub_eq]
  omega

theorem budget {a b c d e : ℕ}
    (h : (s5 a b c d e) + 2*(negatives a b c d e) < 102005473280) :
    ∑ k, |weight a b c d e k| < 2^34 ∧ negatives a b c d e ≤ 2^34 := by
  simp only [s5_eq, negatives, Nat.sub_eq, sum_weights, weight_at a b c d e, abs_nat,
    abs_of_nonneg (show (0:ℤ) ≤ 2^30 by decide)] at h ⊢
  omega

theorem sub_cast {a b : ℕ} {z : ℤ} (hz : 0 ≤ z) (he : (a:ℤ) - b = z) :
    ((Nat.sub a b : ℕ) : ℤ) = z :=
  (Nat.cast_sub (by omega : b ≤ a)).trans he

theorem mul_cast (a b : ℕ) : ((Nat.mul a b : ℕ) : ℤ) = (a:ℤ)*b := Nat.cast_mul ..
theorem add_cast (a b : ℕ) : ((Nat.add a b : ℕ) : ℤ) = (a:ℤ)+b := Nat.cast_add ..

theorem combine_eq (cols : ℕ → ℕ) (a b c d e : ℕ)
    (hp : 0 ≤ fieldSum cols (weight a b c d e)) :
    (combine cols a b c d e : ℤ) = fieldSum cols (weight a b c d e) := by
  apply sub_cast hp
  simp only [s5_eq, Nat.mul_eq, Nat.add_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, fieldSum,
    sum_weights, weight_at a b c d e, signed, lookup,
    show (0:Fin 5).val + 1 = 1 by rfl, show (1:Fin 5).val + 1 = 2 by rfl,
    show (2:Fin 5).val + 1 = 3 by rfl, show (3:Fin 5).val + 1 = 4 by rfl,
    show (4:Fin 5).val + 1 = 5 by rfl]
  ring

end
end T17.Fast

