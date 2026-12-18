import T17.RankStripeBounds

/-! Remove a fixed bias and sum magnitudes with two masks. -/
noncomputable section
namespace T17.Rank.Fast.Stripe
open CAP CAP.PSD

def flag (x : ℕ) := if x < pad then 1 else 0

theorem flag_head {x : ℕ} (h : x < 2^width) :
    pad - (x &&& pad) = pad * flag x := by
  have hp : 2^136 - 2^135 = pad := by decide
  have he : x &&& pad = 2^135 * (x / 2^135) := by
    rw [← hp, and_hi 136 135 x (by decide) h]
  rw [he, flag, pad_eq]
  split <;> omega

theorem flag_mag {x : ℕ} (h : x < 2^width) :
    let lo := x &&& (pad-1)
    let neg := x &&& ((pad-1)*flag x)
    neg ≤ lo ∧ neg ≤ pad*flag x ∧
      lo-neg+(pad*flag x-neg) = mag x pad := by
  have h2 := h.trans_eq pad_bound.symm
  simp only [flag, mag, Nat.add_eq, Nat.sub_eq]
  split <;>
    simp only [mul_one, mul_zero, Nat.and_zero, pad_eq, Nat.and_two_pow_sub_one_eq_mod] at * <;>
    omega

theorem constant_rep (c : ℕ) : c * ones stride 17 = packSum stride 17 (fun _ => c) :=
  (congrArg (c*·) (ones_eq stride 17 stride_pos)).trans (packSum_const _ _ _).symm

theorem hbound : pad < 2^stride :=
  (show pad < 2^width by decide).trans_le (Nat.pow_le_pow_right (by decide) narrow)

def negHeads (d : ℕ) :=
  let h := Nat.mul pad (ones stride 17)
  Nat.sub h (Nat.land d h)

def negMask (d : ℕ) :=
  Nat.mul (Nat.shiftRight (negHeads d) 135) (Nat.sub pad 1)

def chargesWord (d : ℕ) :=
  let m := Nat.mul (Nat.sub pad 1) (ones stride 17)
  let neg := Nat.land d (negMask d)
  Nat.add (Nat.sub (Nat.land d m) neg) (Nat.sub (negHeads d) neg)

def charges (d : ℕ) := slot stride (Nat.mul (chargesWord d) (ones stride 17)) 16

variable {f : ℕ → ℕ}

theorem head_rep (hf : ∀ i < 17, f i < 2^width) :
    negHeads (packSum stride 17 f) = pad * packSum stride 17 (fun i => flag (f i)) := by
  have ht : ∀ i < 17, f i < 2^stride := fun i hi =>
    (hf i hi).trans_le (Nat.pow_le_pow_right (by decide) narrow)
  rw [negHeads, Nat.sub_eq, Nat.mul_eq, constant_rep, Nat.land_eq,
    packSum_and _ _ _ _ ht (fun _ _ => hbound), packSum_sub _ _ _ _ (fun _ _ => Nat.and_le_right),
    ← packSum_mul]
  exact packSum_congr _ _ fun i hi => flag_head (hf i hi)

theorem mask_rep' (hf : ∀ i < 17, f i < 2^width) :
    negMask (packSum stride 17 f) = packSum stride 17 (fun i => (pad-1)*flag (f i)) := by
  change (negHeads (packSum stride 17 f) >>> 135) * (pad-1) = _
  rw [head_rep hf, Nat.shiftRight_eq_div_pow, ← pad_eq, Nat.mul_div_cancel_left _ (by decide : 0 < pad),
    mul_comm, packSum_mul]


theorem charges_rep (hf : ∀ i < 17, f i < 2^width) :
    chargesWord (packSum stride 17 f) = packSum stride 17 (fun i => mag (f i) pad) := by
  have ht : ∀ i < 17, f i < 2^stride := fun i hi =>
    (hf i hi).trans_le (Nat.pow_le_pow_right (by decide) narrow)
  have hn : ∀ i < 17, (pad-1)*flag (f i) < 2^stride :=
    fun _ _ => by have := hbound; unfold flag; split <;> simp only [mul_one,mul_zero] <;> omega
  have hle : pad - 1 < 2^stride := (Nat.sub_le _ _).trans_lt hbound
  simp only [chargesWord, Nat.mul_eq, Nat.add_eq, Nat.sub_eq, Nat.land_eq,
    mask_rep' hf, constant_rep, packSum_and _ _ _ _ ht hn, packSum_and _ _ _ _ ht (fun _ _ => hle),
    head_rep hf, ← packSum_mul]
  rw [packSum_sub _ _ _ _ (fun i hi => (flag_mag (hf i hi)).1),
      packSum_sub _ _ _ _ (fun i hi => (flag_mag (hf i hi)).2.1), ← packSum_add]
  exact packSum_congr _ _ fun i hi => (flag_mag (hf i hi)).2.2

theorem charges_eq (hf : ∀ i < 17, f i < 2^width) :
    charges (packSum stride 17 f) = ∑ j : Label, mag (f j.val) pad := by
  have hm : ∀ i < 17, mag (f i) pad < 2^width := fun i hi => by
    have h := (hf i hi).trans_eq pad_bound.symm
    have hp : 0 < pad := by decide
    simp only [mag, Nat.sub_eq, Nat.add_eq, ← pad_bound]
    omega
  have hw : 17*2^width ≤ 2^stride := by decide +kernel
  change slot stride (chargesWord _ * ones stride 17) (17-1) = _
  rw [charges_rep hf, ones_eq stride 17 stride_pos,
    slot_mul_packSum stride 17 _ _ (2^width) (by decide) (Nat.two_pow_pos _) hw
      (fun i _ hi _ => by simpa only [mul_one] using hm i hi)]
  simp only [mul_one]
  exact (Fin.sum_univ_eq_sum_range (fun i => mag (f i) pad) 17).symm

end T17.Rank.Fast.Stripe

