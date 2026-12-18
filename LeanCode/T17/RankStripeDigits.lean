import T17.RankWire

/-!
# Simultaneous convolution on all rows of a 17 by 17 matrix

Take the middle base-2^136 digit of each group of 17 output digits.
These isolated digits correspond to the rowwise scalar products.
-/
noncomputable section
namespace T17.Rank.Fast.Stripe
open CAP CAP.PSD Finset

def stride := 2312
def pad := Nat.shiftLeft 1 135
def headMask := Nat.mul (mask width) (ones stride 17)
def grasp (x : ℕ) := Nat.land (Nat.shiftRight x 2176) headMask

theorem stride_pos : 0 < stride := by decide
theorem narrow : width ≤ stride := by decide
theorem mask_lt : mask width < 2^stride :=
  (show mask width < 2^width by rw [mask_eq]; exact Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos).trans_le
    (Nat.pow_le_pow_right (by decide) narrow)

theorem mask_rep : headMask = packSum stride 17 (fun _ => mask width) := by
  rw [headMask, Nat.mul_eq, ones_eq _ _ stride_pos, ← packSum_const]

theorem head_lt : headMask < 2^(stride*17) :=
  mask_rep.trans_lt (packSum_lt _ _ _ (fun _ _ => mask_lt))

theorem slot_and (a b j : ℕ) :
    slot stride (a &&& b) j = slot stride a j &&& slot stride b j := by
  rw [slot_eq, Nat.and_div_two_pow, Nat.and_mod_two_pow, slot_eq, slot_eq]

theorem slot_head (j : ℕ) (hj : j < 17) : slot stride headMask j = mask width := by
  rw [mask_rep, slot_packSum _ _ _ (fun _ _ => mask_lt) _ hj]

set_option exponentiation.threshold 2400 in
theorem slot_low (x j : ℕ) :
    slot stride (x >>> 2176) j &&& mask width = slot width x (17*j+16) := by
  rw [slot_eq, mask_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _
    (pow_dvd_pow (2 : ℕ) narrow), slot_eq, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
    ← pow_add]
  rw [show 2176 + stride*j = width*(17*j+16) by unfold stride width; ring]

theorem grasp_eq (x : ℕ) :
    grasp x = packSum stride 17 (fun j => slot width x (17*j+16)) :=
  have ht : grasp x < 2^(stride*17) := Nat.and_le_right.trans_lt head_lt
  (packSum_slot stride 17 (grasp x) ht).symm.trans
    (packSum_congr stride 17 fun j hj => by
      change slot stride ((x >>> 2176) &&& headMask) j = _
      rw [slot_and, slot_head j hj, slot_low])

private theorem bounded {x : ℕ} (h : usable x = true) {i : ℕ} (hi : i < 289) :
    slot width x i < 2^65 :=
  let a : Label := ⟨i/17,by omega⟩
  let b : Label := ⟨i%17,by omega⟩
  have he : slot width (row x a) b = slot width x i := by
    rw [Small.row_slot, show 17*a.val+b.val=i by simp [a,b,Nat.div_add_mod]]
    rfl
  he ▸ (colOk_sound width 17 65 _ (by decide) (by decide)
    (Labels.allV_sound h a)).2 b b.isLt

theorem narrow_digit {x : ℕ} (h : usable x = true) :
    ∀ i < 289, slot width x i < 2^65 :=
  fun _ hi => bounded h hi


private theorem center_raw (f g : ℕ → ℕ)
    (hf : ∀ i < 17, f i < 2^65) (hg : ∀ j < 289, g j < 2^65)
    (j : ℕ) (hj : j < 17) :
    slot width (packSum width 17 f * packSum width 289 g) (17*j+16) =
      ∑ i ∈ range 17, f i * g (17*j+16-i) := by
  have hc : ∀ i k, i < 17 → k < 289 → f i * g k < 2^130 :=
    fun i k hi hk =>
      (Nat.mul_lt_mul'' (hf i hi) (hg k hk)).trans_eq (by decide)
  have hv (k : ℕ) (_ : k < 17+289-1) : convAt 17 289 f g k < 2^width :=
    (convAt_lt 17 289 f g _ (by decide) (by decide) hc k).trans_le (by decide)
  rw [packSum_mul_packSum width 17 289 f g (by decide) (by decide),
    slot_packSum _ _ _ hv _ (by omega), convAt, ← Finset.sum_range_add_sum_Ico _ (show 17 ≤ 17*j+16+1 by omega)]
  rw [sum_eq_zero (s := Ico 17 (17*j+16+1)) (fun k hk => by
    rw [if_neg (not_lt.mpr (mem_Ico.mp hk).1), zero_mul]), add_zero]
  exact sum_congr rfl fun k hk => by rw [if_pos (mem_range.mp hk), if_pos (by omega)]

theorem all_rows {b : ℕ} (hb : usable b = true) (hb' : b < 2^(width*289))
    (x : ℕ) (hx : colOk width 17 65 x = true) :
    grasp (revP width x 17 * b) = packSum stride 17
      (fun j => dotP width 17 x (revP width (row b (Labels.vertex j)) 17)) := by
  have hc := colOk_sound width 17 65 _ (by decide) (by decide) hx
  have hl (i : ℕ) (_ : i < 17) : slot width x (17-1-i) < 2^65 := hc.2 _ (by omega)
  rw [grasp_eq, revP_eq]
  refine packSum_congr _ _ fun j hj => ?_
  have he : ∀ i : ℕ, i < 17 → 17*j+16-i = 17*j + (17-1-i) := by intros; omega
  have hk := center_raw _ (slot width b) hl (narrow_digit hb) j hj
  rw [packSum_slot _ _ b hb'] at hk
  rw [hk]
  have cr := colOk_sound width 17 65 _ (by decide) (by decide) (Labels.allV_sound hb (Labels.vertex j))
  rw [dotP_eq width 17 65 5 _ _ (by decide) (by decide) (by decide) hc.1 hc.2 cr.2,
      ← sum_range_reflect (fun i => slot width x i * slot width (row b (Labels.vertex j)) i) 17]
  exact sum_congr rfl fun k hk => by
    have hrow : slot width (row b (Labels.vertex j)) (17-1-k) = slot width b (17*j+(17-1-k)) :=
      by simpa only [Labels.vertex, Nat.mod_eq_of_lt hj] using!
        Small.row_slot b (Labels.vertex j) ⟨17-1-k, by omega⟩
    rw [he k (mem_range.mp hk), hrow]

end T17.Rank.Fast.Stripe

