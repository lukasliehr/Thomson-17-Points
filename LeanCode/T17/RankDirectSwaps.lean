import T17.RankDirectPrimitive

/-! Simultaneously reverse all 17 groups of 16 lanes. Four fixed mask
exchanges replace the scalar per-row reversal. -/
noncomputable section
namespace T17.Rank.Direct.Swaps
open CAP CAP.PSD CAP.Enum Fast
set_option maxRecDepth 12000
set_option exponentiation.threshold 10240

def bitmask (s : ℕ) :=
  Nat.mul (ones (Nat.mul 72 s) (Nat.div 136 s)) (mask (Nat.mul 36 s))

def swap (s x : ℕ) :=
  let m := bitmask s
  Nat.lor (Nat.land m (Nat.shiftRight x (Nat.mul 36 s)))
    (Nat.shiftLeft (Nat.land m x) (Nat.mul 36 s))

def reverse (x : ℕ) := swap 8 (swap 4 (swap 2 (swap 1 x)))

def chosen (s i : ℕ) := Nat.beq (slot w (bitmask s) i) (mask w)
def dest (s i : ℕ) := if chosen s i then s+i else i-s

def appropriate (s i : ℕ) :=
  if chosen s i then
    Nat.blt i s || Nat.beq (slot w (bitmask s) (i-s)) 0
  else
    Nat.ble s i && Nat.beq (slot w (bitmask s) i) 0 && chosen s (i-s)

def transit (i : ℕ) :=
  let a := dest 8 i
  let b := dest 4 a
  let d := dest 2 b
  appropriate 8 i && appropriate 4 a && appropriate 2 b && appropriate 1 d &&
    Nat.beq (dest 1 d) (16*(i/16) + (15-i%16))

set_option maxHeartbeats 0 in
theorem routed : allBelow transit 272 = true := by decide +kernel

theorem and_slot (a b j : ℕ) :
    slot w (a &&& b) j = slot w a j &&& slot w b j := by
  rw [slot_eq,Nat.and_div_two_pow,Nat.and_mod_two_pow,slot_eq,slot_eq]

theorem or_slot (a b j : ℕ) :
    slot w (a ||| b) j = slot w a j ||| slot w b j := by
  rw [slot_eq,Nat.or_div_two_pow,Nat.or_mod_two_pow,slot_eq,slot_eq]

theorem allbits (x i : ℕ) :
    mask w &&& slot w x i = slot w x i := by
  rw [mask_eq,Nat.and_comm,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (slot_lt _ _ _)]

theorem left_slot (x s i : ℕ) :
    slot w (x <<< (w*s)) i = if s ≤ i then slot w x (i-s) else 0 := by
  by_cases h : s ≤ i
  · have he : (x <<< (w*s)) / 2^(w*s) = x := by
      rw [Nat.shiftLeft_eq,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    rw [if_pos h,← Nat.add_sub_of_le h,← slot_div w _ s (i-s),he,Nat.add_sub_cancel_left]
  · have he : (x <<< (w*s)) % 2^(w*s) = 0 := by
      rw [Nat.shiftLeft_eq,Nat.mul_mod_left]
    rw [if_neg h,← slot_mod w _ s i (not_le.mp h),he]
    simp [slot_eq]

theorem at_lane (x s i : ℕ) (h : appropriate s i = true) :
    slot w (swap s x) i = slot w x (dest s i) := by
  change slot w ((bitmask s &&& (x >>> (w*s))) |||
      ((bitmask s &&& x) <<< (w*s))) i = _
  rw [or_slot,left_slot,and_slot,Nat.shiftRight_eq_div_pow,slot_div]
  unfold appropriate at h
  unfold dest
  by_cases h1 : chosen s i = true
  · rw [if_pos h1] at h ⊢
    unfold chosen at h1
    rw [Nat.beq_eq.mp h1,allbits]
    rcases Bool.or_eq_true_iff.mp h with h|h
    · rw [if_neg (not_le.mpr (Nat.blt_eq.mp h)),Nat.or_zero]
    · rw [and_slot,Nat.beq_eq.mp h,Nat.zero_and,ite_self,Nat.or_zero]
  · rw [if_neg h1] at h ⊢
    simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,chosen] at h
    rw [if_pos h.1.1,h.1.2,Nat.zero_and,Nat.zero_or,and_slot,h.2,allbits]

end T17.Rank.Direct.Swaps
