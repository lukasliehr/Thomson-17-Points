import T17.MatrixExpand

/-! Certified widening of the 289 compact input lanes by nine shifts.
A row of the output is read directly without building any list of digits. -/
namespace T17.Rank.Fast.Small
open CAP
set_option exponentiation.threshold 40000
noncomputable section

theorem fromSlot (w j b X : ℕ) (hb : b < w) :
    (slot w X j).testBit b = X.testBit (w*j+b) := by
  rw [slot_eq, Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  simp only [hb,decide_true,Bool.true_and]

theorem laneMask (w k m j b : ℕ) (hw : k < w) (hj : j < m) (hb : b < w) :
    (mask k * ones w m).testBit (w*j+b) = decide (b < k) :=
  have e : mask k * ones w m = packSum w m (fun _ => mask k) :=
    (congrArg (mask k * ·) (ones_eq w _ (Nat.zero_lt_of_lt hw))).trans
      (packSum_const _ _ _).symm
  have ck : mask k < 2^w :=
    (mask_eq k).trans_lt (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) hw))
  by
    rw [← fromSlot w j b _ hb, e, slot_packSum _ _ _ (fun _ _ => ck) _ hj,
        mask_eq, Nat.testBit_two_pow_sub_one]

def Space (k src X : ℕ) : Prop :=
  ∀ j b, k*j < 289 → b < 136*k →
    X.testBit (136*k*j+b) = (decide (b < 32*k) && src.testBit (32*k*j+b))

theorem first {x : ℕ} (h : x < 2^9248) : Space 512 x x :=
  fun j b hj hb =>
    have hz : j = 0 := by omega
    by
      simp only [hz, Nat.mul_zero, Nat.zero_add]
      exact if e : b < 32*512 then by simp [e] else by
        simp [e, Nat.testBit_lt_two_pow (h.trans_le
          (Nat.pow_le_pow_right (by decide) (show 9248 ≤ b by omega)))]

theorem spread_bit {k j b : ℕ} (hk : 0 < k) (hj : k*j < 289) (hb : b < 136*k) (X : ℕ) :
    (spread k X).testBit (136*k*j+b) =
      (((X.testBit (136*k*j+b)) ||
        (decide (136*k*j+b ≥ 104*k) && X.testBit (136*k*j+b-104*k))) && decide (b < 32*k)) :=
  have hidx : j < (288+k)/k := by
    rw [Nat.lt_div_iff_mul_lt hk]
    rw [Nat.mul_comm j k]
    omega
  have s : spread k X = (X ||| X <<< (104*k)) &&& (mask (32*k) * ones (136*k) ((288+k)/k)) :=
    (show frcN X (fun r => (r ||| r <<< (104*k)) &&& (mask (32*k) *
        ones (136*k) ((288+k)/k))) = _ from rfl)
  by rw [s,Nat.testBit_and, Nat.testBit_or,Nat.testBit_shiftLeft,laneMask _ _ _ _ _ (by omega) hidx hb]


theorem spread_even {k i b src X : ℕ} (hk : 0 < k) (hi : k*(2*i) < 289)
    (hb : b < 32*k) (h : Space (2*k) src X) :
    (spread k X).testBit (136*k*(2*i)+b) = src.testBit (32*k*(2*i)+b) :=
  have hz : (2*k)*i < 289 := (show 2*k*i = k*(2*i) by ring).trans_lt hi
  have he : X.testBit (136*k*(2*i)+b) = src.testBit (32*k*(2*i)+b) := by
    simpa only [show 136*(2*k)*i = 136*k*(2*i) by ring,show 32*(2*k)*i = 32*k*(2*i) by ring,
      show b < 32*(2*k) by omega,decide_true, Bool.true_and] using h i b hz (by omega)
  have h0 : (decide (136*k*(2*i)+b ≥ 104*k) &&
      X.testBit (136*k*(2*i)+b-104*k)) = false := by
    cases i with
    | zero => simp [show ¬ (b ≥ 104*k) by omega]
    | succ j =>
      have eq : 136*k*(2*(j+1))+b-104*k = 136*(2*k)*j+(168*k+b) :=
        Nat.sub_eq_of_eq_add (by ring)
      have hj : 2*k*j < 289 := lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_succ j)) hz
      rw [eq,h _ _ hj (by omega)]
      simp [show ¬(168*k+b < 32*(2*k)) by omega]
  by rw [spread_bit hk hi (by omega),he,h0,decide_eq_true hb,Bool.or_false,Bool.and_true]

theorem spread_odd {k i b src X : ℕ} (hk : 0 < k) (hi : k*(2*i+1) < 289)
    (hb : b < 32*k) (h : Space (2*k) src X) :
    (spread k X).testBit (136*k*(2*i+1)+b) = src.testBit (32*k*(2*i+1)+b) :=
  have hz : 2*k*i < 289 :=
    lt_of_le_of_lt (by rw [show 2*k*i=k*(2*i) by ring]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)) hi
  have eg : 136*k*(2*i+1)+b = 136*(2*k)*i+(32*k+b) + 104*k := by ring
  have en : X.testBit (136*k*(2*i+1)+b) = false := by
    rw [show 136*k*(2*i+1)+b = 136*(2*k)*i+(136*k+b) by ring, h i _ hz (by omega)]
    simp [show ¬(136*k+b < 32*(2*k)) by omega]
  have er : X.testBit (136*k*(2*i+1)+b-104*k) = src.testBit (32*k*(2*i+1)+b) := by
    rw [Nat.sub_eq_of_eq_add eg, h i _ hz (by omega)]
    simp only [show 32*k+b < 32*(2*k) by omega, decide_true, Bool.true_and,
      show 32*(2*k)*i+(32*k+b) = 32*k*(2*i+1)+b by ring]
  by rw [spread_bit hk hi (by omega),en,er, decide_eq_true hb,
    decide_eq_true (show 136*k*(2*i+1)+b ≥ 104*k by omega),
    Bool.true_and,Bool.false_or,Bool.and_true]


theorem advance {k x w : ℕ} (hk : 0 < k) (h : Space (2*k) x w) :
    Space k x (spread k w) :=
  fun j b hj hb =>
    if he : b < 32*k then by
      simp only [he,decide_true,Bool.true_and]
      exact (show j = 2*(j/2) ∨ j = 2*(j/2)+1 from by omega).elim
        (fun e => by rw [e]; exact spread_even hk (by rw [← e]; exact hj) he h)
        (fun e => by rw [e]; exact spread_odd hk (by rw [← e]; exact hj) he h)
    else by simp [spread_bit hk hj hb,he]

theorem spread_all {x : ℕ} (h : x < 2^9248) : Space 1 x (widen x) :=
  advance (by decide) (advance (by decide) (advance (by decide)
    (advance (by decide) (advance (by decide) (advance (by decide)
    (advance (by decide) (advance (by decide) (advance (by decide) (first h)))))))))

theorem slot_wide {x : ℕ} (h : x < 2^9248) {j : ℕ} (hj : j < 289) :
    slot 136 (widen x) j = slot 32 x j :=
  Nat.eq_of_testBit_eq fun b =>
    if hb : b < 136 then by
      rw [fromSlot _ _ _ _ hb]
      have hbit : (widen x).testBit (136*j+b) = (decide (b < 32) && x.testBit (32*j+b)) := by
        simpa only [mul_one] using (spread_all h j b (by omega) hb)
      exact if hb' : b < 32 then by simp [hbit,hb',fromSlot _ _ _ _ hb']
        else by simp [hbit,hb',Nat.testBit_lt_two_pow
          ((slot_lt 32 x j).trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt hb')))]
    else by rw [Nat.testBit_lt_two_pow ((slot_lt 136 _ _).trans_le
      (Nat.pow_le_pow_right (by decide) (le_of_not_gt hb))), Nat.testBit_lt_two_pow
      ((slot_lt 32 _ _).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]


theorem final_size (x : ℕ) : spread 1 x < 2^(136*289) :=
  have w : mask 32 < 2^136 := by rw [mask_eq]; decide
  have e : mask 32 * ones 136 289 = packSum 136 289 (fun _ => mask 32) := by
    rw [ones_eq _ _ (by decide),packSum_const 136 289 (mask 32)]
  have lim := e.trans_lt (packSum_lt _ _ _ (fun _ _ => w))
  have h : spread 1 x = (x ||| x <<< 104) &&& (mask 32 * ones 136 289) := rfl
  h.trans_lt (Nat.and_le_right.trans_lt lim)


theorem faith {x : ℕ} (h : x < 2^9248) : faithful x = true :=
  have hsize : widen x < 2^(136*289) :=
    final_size (spread 2 (spread 4 (spread 8 (spread 16 (spread 32
      (spread 64 (spread 128 (spread 256 x))))))))
  have he : widen x = packSum 136 289 (slot 32 x) :=
    (packSum_slot 136 289 _ hsize).symm.trans
      (packSum_congr _ _ (fun _ j => slot_wide h j))
  have hr : T17.Bern.repack 32 136 9 289 x = packSum 136 289 (slot 32 x) :=
    (congrArg (T17.Bern.repack 32 136 9 289) (packSum_slot 32 289 x h).symm).trans
      (T17.Bern.repack_spec _ _ _ _ _ (by decide) (fun j _ => slot_lt 32 x j))
  Bool.and_eq_true_iff.mpr
    ⟨Nat.blt_eq.mpr (h.trans_eq (Nat.one_shiftLeft 9248).symm),
      Nat.beq_eq.mpr (he.trans hr.symm)⟩

end
end T17.Rank.Fast.Small
#print axioms T17.Rank.Fast.Small.faith

