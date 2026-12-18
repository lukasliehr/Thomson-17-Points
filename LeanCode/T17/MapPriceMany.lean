import T17.MapPriceGate

/-! C09 histogram thresholds evaluated in parallel. Each threshold gets its
own copy of the byte matrix, separated by enough room for the mask. -/
noncomputable section
open CAP T17.Labels T17.Drawing Finset
namespace T17.Maps.Walk.Price.Many
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 6000

def filterSlots (w n x k d : ℕ) :=
  Nat.shiftRight (Nat.land x (Nat.mul (Nat.shiftLeft k d) (ones w n))) d

theorem slot_and (w x y i : ℕ) :
    slot w (x &&& y) i = slot w x i &&& slot w y i := by
  simp only [slot,Nat.land_eq,Nat.shiftRight_eq,Nat.shiftRight_and_distrib,Nat.and_assoc]
  rw [←Nat.and_assoc (mask w),Nat.and_comm (mask w),Nat.and_assoc,Nat.and_self]

theorem shift_mask (x k d : ℕ) :
    x &&& (k <<< d) = 2^d * ((x >>> d) &&& k) := by
  rw [mul_comm,←Nat.shiftLeft_eq,Nat.shiftLeft_and_distrib]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : d ≤ i
  · simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
      decide_eq_true hi,Bool.true_and,Nat.add_sub_of_le hi]
  · simp [Nat.testBit_and,Nat.testBit_shiftLeft,hi]

theorem filterSlots_eq {w n k d : ℕ} (h : k <<< d < 2^w) (hw : 0 < w) (x : ℕ) :
    filterSlots w n x k d =
      packSum w n (fun j => (slot w x j >>> d) &&& k) := by
  let y := (k <<< d) * ones w n
  have ey : y = packSum w n (fun _ => k <<< d) := by
    rw [packSum_const,←ones_eq _ _ hw]
  have byy : y < 2^(w*n) := ey.trans_lt (packSum_lt _ _ _ fun _ _ => h)
  have bound : x &&& y < 2^(w*n) := Nat.and_le_right.trans_lt byy
  have e : x &&& y = 2^d * packSum w n (fun j => (slot w x j >>> d) &&& k) := by
    rw [←packSum_slot _ _ _ bound,←packSum_mul]
    refine packSum_congr _ _ fun j hj => ?_
    rw [slot_and,ey,slot_packSum _ _ _ (fun _ _ => h) _ hj,shift_mask]
  change (x &&& y) >>> d = _
  rw [e,Nat.shiftRight_eq_div_pow,Nat.mul_div_cancel_left _ (Nat.two_pow_pos d)]

def flags (w n z o : ℕ) :=
  filterSlots w n (Nat.add (Nat.mul z (ones w n)) o) upper8 7

theorem flags_eq {w n z : ℕ} (hw : 2314 ≤ w) (hz : z < 2^2312) (k : ℕ → ℕ) :
    flags w n z (packSum w n (fun j => offset8 (k j))) =
      packSum w n (fun j => markers z (k j)) := by
  have hu : upper8 <<< 7 < 2^w :=
    (by decide +kernel : upper8 <<< 7 < 2^2314).trans_le (Nat.pow_le_pow_right (by decide) hw)
  have hb (j : ℕ) (_ : j < n) : z + offset8 (k j) < 2^w := by
    have he : offset8 (k j) ≤ 128*ones 8 289 :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have hh : 128*ones 8 289 < 2^2312 := by decide +kernel
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) hw)
    omega
  rw [flags,filterSlots_eq hu (by omega),Nat.add_eq,Nat.mul_eq,ones_eq _ _ (by omega),
    ←packSum_const,←packSum_add]
  refine packSum_congr _ _ fun j hj => ?_
  rw [slot_packSum _ _ _ hb _ hj]
  rfl

end T17.Maps.Walk.Price.Many
#print axioms T17.Maps.Walk.Price.Many.flags_eq
