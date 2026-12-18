import T17.RankStripeDigits
import Mathlib.Algebra.BigOperators.Intervals

/-! Align one 17-entry word with the separated result slots. -/
noncomputable section
namespace T17.Rank.Fast.Stripe
open CAP CAP.PSD Finset

def widenY (x : ℕ) := Nat.land (Nat.mul x (ones 2176 17)) headMask

theorem wide_center (x j : ℕ) :
    slot stride x j &&& mask width = slot width x (17*j) := by
  rw [slot_eq, mask_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _
    (pow_dvd_pow (2 : ℕ) narrow), slot_eq, show stride*j = width*(17*j) by unfold stride width; ring]

def spreadOnes (i : ℕ) : ℕ := if i%16 = 0 then 1 else 0

theorem spread_rep :
    ones 2176 17 = packSum width 257 spreadOnes := by
  rw [ones_eq 2176 17 (by decide), packSum, packSum]
  simp only [spreadOnes, ite_mul, one_mul, zero_mul, ←sum_filter]
  exact sum_bij (fun i _ => 16*i)
    (fun i hi => mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hi; omega), by omega⟩)
    (fun _ _ _ _ h => by omega)
    (fun j hj =>
      have hm := mem_range.mp (mem_filter.mp hj).1
      have he := (mem_filter.mp hj).2
      ⟨j/16,mem_range.mpr (by omega),by omega⟩)
    (fun i _ => by rw [show 2176*i = width*(16*i) by unfold width; ring])

private theorem selected (f : ℕ → ℕ) (hf : ∀ i < 17, f i < 2^65)
    (j : ℕ) (hj : j < 17) :
    slot width (packSum width 17 f * packSum width 257 spreadOnes) (17*j) = f j := by
  have hc : ∀ i k, i < 17 → k < 257 → f i * spreadOnes k < 2^65 :=
    fun i k hi _ => by unfold spreadOnes; split <;> simp only [mul_one, mul_zero] <;> first | exact hf i hi | decide
  have hv (k : ℕ) (_ : k < 17+257-1) :
      convAt 17 257 f spreadOnes k < 2^width :=
    (convAt_lt 17 257 f spreadOnes _ (by decide) (by decide) hc k).trans_le (by decide)
  rw [packSum_mul_packSum width 17 257 f _ (by decide) (by decide),
    slot_packSum _ _ _ hv _ (by omega), convAt, sum_eq_single_of_mem j (mem_range.mpr (by omega))]
  · rw [if_pos hj, if_pos (by omega), spreadOnes, if_pos (by omega), mul_one]
  · intro k hk hne
    have hlt := mem_range.mp hk
    simp only [spreadOnes]
    split_ifs <;> omega

theorem widenY_eq {x : ℕ} (hx : colOk width 17 65 x = true) :
    widenY x = packSum stride 17 (slot width x) :=
  have ht : widenY x < 2^(stride*17) := Nat.and_le_right.trans_lt head_lt
  have hc := colOk_sound width 17 65 x (by decide) (by decide) hx
  (packSum_slot stride 17 _ ht).symm.trans (packSum_congr _ _ fun j hj => by
    change slot stride ((x * ones 2176 17) &&& headMask) j = _
    rw [slot_and,slot_head j hj,wide_center,spread_rep]
    have he := selected (slot width x) hc.2 j hj
    rwa [packSum_slot _ _ _ hc.1] at he)

end T17.Rank.Fast.Stripe

