import T17.MatrixProposal
import T17.BernNarrow

/-! Agreement between compact query slopes and their matrix form. -/
namespace T17.Rank.Fast.Small
open CAP
set_option exponentiation.threshold 10000
set_option maxRecDepth 12000
noncomputable section

def faithful (x : ℕ) :=
  Nat.blt x (Nat.shiftLeft 1 9248) &&
  Nat.beq (widen x) (T17.Bern.repack 32 136 9 289 x)

theorem wide_rep {x : ℕ} (h : faithful x = true) :
    widen x = packSum 136 289 (slot 32 x) :=
  let ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  have hx : x < 2^(32*289) := by
    exact (show x < (1 <<< 9248) from Nat.blt_eq.mp ha).trans_eq (Nat.one_shiftLeft (32 * 289))
  (Nat.eq_of_beq_eq_true hb).trans
    ((congrArg (T17.Bern.repack 32 136 9 289) (packSum_slot 32 289 x hx).symm).trans
      (T17.Bern.repack_spec _ _ _ _ _ (by decide) (fun j _ => slot_lt 32 x j)))

theorem row_slot (x : ℕ) (i j : Label) :
    slot width (row x i) j.val = slot 136 x (17*i.val+j.val) := by
  change slot 136 ((x >>> (2312*i.val)) &&& mask 2312) j.val = _
  rw [mask_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  exact (slot_mod 136 (x / 2^(2312*i.val)) 17 j.val j.isLt).trans
    (by rw [show 2312*i.val = 136*(17*i.val) by ring, slot_div])

theorem expand_slot {x : ℕ} (h : faithful x = true) {k : ℕ} (hk : k < 289) :
    slot 136 (expand x) k = slot 32 x k + (2^64 - 2^31) :=
  have he : expand x =
      packSum 136 289 (fun j => slot 32 x j + (2^64-2^31)) :=
    have aux : (2^64 - 2^31)*ones 136 289 =
        packSum 136 289 (fun _ => 2^64 - 2^31) :=
      (congrArg ((2^64 - 2^31) * ·) (ones_eq 136 289 (by decide))).trans
        (packSum_const 136 289 (2^64-2^31)).symm
    (congrArg₂ Nat.add (wide_rep h) aux).trans
      (packSum_add 136 289 (slot 32 x) (fun _ => 2^64 - 2^31)).symm
  (congrArg (fun w => slot 136 w k) he).trans
    (slot_packSum 136 289 (fun i => slot 32 x i + (2^64 - 2^31))
      (fun i _ => by have := slot_lt 32 x i; omega) k hk)

private theorem digit_shift (x : ℕ) :
    ((x + (2^64-2^31) : ℕ) : ℤ) - (bias : ℤ) =
      (x:ℤ) - ((2^31 : ℕ):ℤ) := by
  have e : bias = 2^64 := by decide
  omega

private theorem raw_slot (A : ℕ) (i j : Label) :
    raw A i j = (slot 136 A (17*i.val+j.val) : ℤ) - (bias:ℤ) :=
  congrArg (fun v : ℕ => (v:ℤ) - (bias:ℤ)) (row_slot A i j)

theorem expand_eq {z : ℕ} (hz : faithful z = true) (i j : Label) :
    raw (expand z) i j = (slot 32 z (17*i.val+j.val) : ℤ) - (↑(2^31:ℕ) : ℤ) :=
  (raw_slot (expand z) i j).trans
    ((congrArg (fun v : ℕ => (v:ℤ) - (bias:ℤ))
      (expand_slot hz (k := 17*i.val+j.val) (by omega))).trans (digit_shift _))

end
end T17.Rank.Fast.Small
#print axioms T17.Rank.Fast.Small.expand_eq

