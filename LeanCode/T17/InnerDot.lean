import T17.InnerCode
import CAP.Core.PackedMul

/-! Fast exact dot products of the 64 entries of a radial factor. -/
noncomputable section
namespace T17.Inner.Dot

open CAP Finset

def packVec (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i old => Nat.add old (Nat.shiftLeft (f i) (Nat.mul 96 i))) n

theorem packVec_eq (n : ℕ) (f : ℕ → ℕ) : packVec n f = packSum 96 n f := by
  induction n with
  | zero => simp [packVec]
  | succ n ih =>
    rw [packSum, sum_range_succ]
    exact congrArg₂ (· + ·) ih (Nat.shiftLeft_eq (f n) (96*n))

def dot (f g : ℕ → ℕ) :=
  slot 96 (packVec 64 f * packVec 64 (fun r => g (63-r))) 63

def Valid (f : ℕ → ℕ) := ∀ i, f i < 2^45

theorem dot_eq (f g : ℕ → ℕ) (hf : Valid f) (hg : Valid g) :
    dot f g = ∑ r : Fin 64, f r * g r := by
  have hlt (i j : ℕ) : f i * g (63 - j) < 2^90 :=
    (Nat.mul_lt_mul_of_lt_of_lt (hf i) (hg _)).trans_eq (by decide)
  rw [dot, packVec_eq, packVec_eq, slot_mul_packSum 96 64 f
    (fun i => g (63-i)) (2^90) (by decide) (by decide) (by decide) (fun i j _ _ => hlt i j)]
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun r _ => by rw [show 63 - (64 - 1 - r.val) = r.val by omega]

def vec (row d r : ℕ) := slot 45 row (64*d+r)
theorem valid_vec (row d : ℕ) : Valid (vec row d) := fun _ => slot_lt 45 _ _

def bias := 2^44
def onesVec : ℕ → ℕ := fun _ => 1
theorem valid_ones : Valid onesVec := fun _ => (by decide : 1 < 2^45)

def pos (f g : ℕ → ℕ) := dot f g + 64 * bias * bias
def neg (f g : ℕ → ℕ) := bias * (dot f onesVec + dot onesVec g)

theorem cast_dot (f g : ℕ → ℕ) (hf : Valid f) (hg : Valid g) :
    (pos f g : ℝ) - neg f g =
      ∑ r : Fin 64, (Raw.signed (f r) : ℝ) * (Raw.signed (g r) : ℝ) := by
  rw [pos, neg, dot_eq f g hf hg, dot_eq f onesVec hf valid_ones, dot_eq onesVec g valid_ones hg]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, onesVec,
    mul_one, one_mul, bias, Nat.cast_pow, Raw.signed, Int.cast_sub, Int.cast_ofNat, Int.cast_pow,
    Int.cast_natCast]
  simp only [mul_sub, sub_mul, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

end T17.Inner.Dot

